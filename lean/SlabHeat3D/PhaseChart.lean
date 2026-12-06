import SlabHeat3D.ForcedPropagator
import SlabHeat3D.NativeLegs
import SlabHeat3D.OrderedDecay
import SlabHeat3D.BathLagBalance
import SlabHeat3D.DriveGraph
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def encodePhase (V : Matrix I I ℝ) : Phase n M →L[ℝ] (J → ℝ) :=
  let q := V.mulVecLin.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))
  let p := ContinuousLinearMap.snd ℝ (Field n M) (Field n M)
  let e := fun i : I => ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i
  ContinuousLinearMap.pi (Sum.elim (fun i => (e i).comp q) (fun i => (e i).comp p))

def decodePhase (A : Matrix I I ℝ) : (J → ℝ) →L[ℝ] Phase n M :=
  let e := fun i : J => ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) i
  let q := ContinuousLinearMap.pi (fun i : I => e (.inl i))
  let p := ContinuousLinearMap.pi (fun i : I => e (.inr i))
  (A.mulVecLin.toContinuousLinearMap.comp q).prod p

def slabLinear (V : Matrix I I ℝ) := (energyDriftMatrix V).mulVecLin.toContinuousLinearMap

def referenceDrift (H : Matrix I I ℝ) (x : Phase n M) : Phase n M :=
  (x.2,fun i => -(H *ᵥ x.1) i-friction i*x.2 i)

theorem reference_smooth (H : Matrix I I ℝ) : ContDiff ℝ 1 (referenceDrift H) := by
  refine contDiff_snd.prodMk (contDiff_pi.mpr fun i => ?_)
  have c := (H.mulVecLin.toContinuousLinearMap.contDiff (n:=1)).comp (contDiff_fst (𝕜:=ℝ) (E:=Field n M) (F:=Field n M))
  exact ((contDiff_pi.mp c i).neg).sub (contDiff_const.mul (contDiff_pi.mp contDiff_snd i))

theorem decode_kick (A : Matrix I I ℝ) (v : I → ℝ) :
    decodePhase A (kickVector v)=(0,v) :=
  Prod.ext (mulVec_zero A) rfl

theorem decoded_position (A : Matrix I I ℝ) (i : I) (z : J → ℝ) :
    (decodePhase A z).1 i=energyPositionRow A i ⬝ᵥ z := by
  change (A *ᵥ (fun j => z (.inl j))) i=_
  simp [mulVec,dotProduct,energyPositionRow,Fintype.sum_sum_type]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

theorem decode_encode (x : Phase n M) : decodePhase U⁻¹ (encodePhase U x)=x := by
  refine Prod.ext ?_ rfl
  change U⁻¹ *ᵥ (U *ᵥ x.1)=x.1
  rw [mulVec_mulVec,(physical_energy_root_inverse hν hg he hs).1,one_mulVec]

theorem encode_decode (z : J → ℝ) : encodePhase U (decodePhase U⁻¹ z)=z := by
  funext a
  cases a with
  | inr i => rfl
  | inl i =>
    change (U *ᵥ (U⁻¹ *ᵥ (fun j => z (.inl j)))) i=_
    rw [mulVec_mulVec,(physical_energy_root_inverse hν hg he hs).2.1,one_mulVec]

theorem decode_drift (z : J → ℝ) :
    decodePhase U⁻¹ (slabLinear U z)=referenceDrift H₀ (decodePhase U⁻¹ z) := by
  change decodePhase U⁻¹ (energyDriftMatrix U *ᵥ z)=_
  rw [energy_drift_matrix_action]
  apply Prod.ext
  · change U⁻¹ *ᵥ (U *ᵥ (fun i => z (.inr i)))=_
    rw [mulVec_mulVec,(physical_energy_root_inverse hν hg he hs).1,one_mulVec]
    rfl
  funext i
  change -(U *ᵥ (fun j => z (.inl j))) i-friction i*z (.inr i)=
    -(H₀ *ᵥ (U⁻¹ *ᵥ (fun j => z (.inl j)))) i-friction i*z (.inr i)
  rw [←physical_energy_root_square hν hg he hs,mulVec_mulVec,mul_assoc,
    (physical_energy_root_inverse hν hg he hs).2.1,mul_one]


end
end SlabHeat3D
