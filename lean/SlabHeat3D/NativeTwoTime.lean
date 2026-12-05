import SlabHeat3D.NativeFaceIntegral
import SlabHeat3D.TwoLegBound
import SlabHeat3D.PairMatrixBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs
local notation "Mat" => Matrix J J ℂ
local notation "Root" => Matrix I I ℝ
/-- R5 (40), column b of E(t) diag(H,1) in the native coordinates.
For the physical covariance H is the inverse Hartree stiffness. -/
def nativeTwoTime (W H : Root) (t : ℝ) : Mat := fun a b =>
  (energyChart 1 (hartreeState W W⁻¹ t
    (H *ᵥ (nativeColumn b).1,(nativeColumn b).2)) a:ℂ)

def evolutionMatrix (W : Root) (t : ℝ) : Mat :=
  fun i j => (coefficientEntry W t j i:ℂ)

private theorem initial_chart (b : J) :
    energyChart U (K⁻¹ *ᵥ (nativeColumn b).1,(nativeColumn b).2)=
      energyChart U⁻¹ (nativeColumn b) := by
  have h : K*K⁻¹=1 := by
    apply Matrix.ext
    intro i j
    have e := physical_hartree_column_solve hν oneSpring he
      (fun k => ((physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).1 k).1.le) j
    simpa [Matrix.one_apply,Pi.single_apply] using congrFun e i
  have f : U*K⁻¹=U⁻¹ := by
    calc
      _ = (U⁻¹*U)*U*K⁻¹ := by rw [(physical_energy_root_inverse hν oneSpring he hs).1,Matrix.one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc U⁻¹ U U,physical_energy_root_square hν oneSpring he hs,
          Matrix.mul_assoc,h,Matrix.mul_one]
  simp only [energyChart,mulVec_mulVec,f]

theorem native_two_time_chart (t : ℝ) :
    nativeTwoTime U K⁻¹ t=complexChart U⁻¹*(evolutionMatrix U t*complexChart U⁻¹) := by
  ext a b : 1
  let y := oneStateFlow U t (energyChart U⁻¹ (nativeColumn b))
  have e (i : J) : (evolutionMatrix U t*complexChart U⁻¹) i b=(y i:ℂ) := by
    unfold y
    rw [←slab_evolution_real,native_column_chart,Matrix.mul_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [Matrix.mul_apply]
  simp_rw [e]
  simp only [complexChart,←Complex.ofReal_mul,←Complex.ofReal_sum,nativeTwoTime,hartreeState,
    initial_chart hν he hs]
  cases a with
  | inl i => rw [chart_entry_left]; simp [energyChart,y]
  | inr i => rw [chart_entry_right]; rfl

theorem native_two_time_bound {t : ℝ} (ht : 0≤t) :
    PairBound (nativeTwoTime U K⁻¹ t) ((1+1/ν)^2) := by
  have p : 0≤1+1/ν := by positivity
  have d : PairBound (complexChart U⁻¹) (1+1/ν) := by
    apply matrix_pair_of_action
    intro z
    exact coeff_of_square p (array_bound_complex (inverse_chart_bound hν oneSpring he hs) z)
  have s : PairBound (evolutionMatrix U t) 1 := by
    apply matrix_pair_of_action
    intro z
    have e : evolutionMatrix U t *ᵥ z=slabEvolution U t z := by
      funext i
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [e,one_mul]
    exact slab_evolution_contract hν he hs ht z
  rw [native_two_time_chart,sq]
  have a := matrix_pair_mul zero_le_one p s d
  rw [one_mul] at a
  exact matrix_pair_mul p p d a

end
end SlabHeat3D
