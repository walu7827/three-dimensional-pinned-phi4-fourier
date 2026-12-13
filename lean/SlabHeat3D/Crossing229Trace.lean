import SlabHeat3D.Crossing229Balance
import SlabHeat3D.Crossing230Matrix
import SlabHeat3D.SourceSlotMove
import SlabHeat3D.StatePairLoss
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "Y" => hartreeState U U⁻¹

variable {B : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ}
  {F : Field n M → Field n M → ℝ}
local notation "D" => decodeEnergy U⁻¹

def reads229 (V : Mat) (B : J → J → ℂ) (F : Field n M → Field n M → ℝ) : Prop :=
  ∀ z : J → ℝ,cPair B (fun i => (z i:ℂ)) (fun i => (z i:ℂ)) =
    2*(F (decodeEnergy V⁻¹ z).1 (decodeEnergy V⁻¹ z).2:ℂ)

theorem instant229 (r : reads229 U B F) (t : ℝ) :
    (∑ i,∑ j,((momentumSign i:ℂ)*(momentumSign j:ℂ)*faceTimeHessian U t i j)*B i j)=
      2*impulseSum229 U F t := by
  rw [←source_move_slots U (forward_root_symmetric hν zero_le_one he hs),impulseSum229,mul_sum]
  apply sum_congr rfl
  intro o _
  let z := oneStateFlow U t (energyChart U (impulse229 (n:=n) o))
  have e : energyColumn U t (portLeg n o)=(fun i => (z i:ℂ)) := by
    funext i
    simp only [z,impulse_chart229,state_basis_entry,energyColumn]
  rw [transportedHessian,e,r z]
  change faceSign o*(2*(F (signal229 U o t).1 (signal229 U o t).2:ℂ))=_
  ring

theorem trace229 (r : reads229 U B F) {t : ℝ} (ht : 0≤t) :
    reversedQuadraticTrace (bracket230 U t) B=
      (∫ s in (0:ℝ)..t,impulseSum229 U F s)/(slabVolume n M:ℂ) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have i (a b : J) : Integrable (fun s =>
      ((momentumSign a:ℂ)*(momentumSign b:ℂ)*faceTimeHessian U s a b)*B a b) μ :=
    (((face_time_integrable hν zero_le_one he hs a b).mono_set
      (show Ioc 0 t ⊆ Ioi 0 from Set.Ioc_subset_Ioi_self)).const_mul _).mul_const _
  have e := congrArg (fun f : ℝ → ℂ => ∫ s,f s ∂μ) (funext (instant229 hν he hs r))
  dsimp only at e
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b)),
    integral_const_mul] at e
  simp_rw [show ∀ a : J,(∫ s,∑ b,((momentumSign a:ℂ)*(momentumSign b:ℂ)*
      faceTimeHessian U s a b)*B a b ∂μ)=_ from
        fun a => integral_finset_sum _ (fun b _ => i a b)] at e
  simp only [integral_mul_const,integral_const_mul] at e
  rw [reversedQuadraticTrace,Complex.real_smul,intervalIntegral.integral_of_le ht]
  unfold bracket230
  dsimp [μ] at e
  rw [e]
  push_cast
  ring

end
end SlabHeat3D
