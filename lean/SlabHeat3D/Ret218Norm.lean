import SlabHeat3D.Ret218Limit
import SlabHeat3D.Bulk205Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

/-- The open-board combination needed by (205) in the proof of (220).
The argument 2B gives exactly the cutoff in R24. -/
theorem local_return218 {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ) (B : ℝ) :
    (6:ℝ) • kernel197 U 0 false-ret218 U B=localMatrix203 U (2*B) := rfl

include scale hd aspect in
/-- Uniform operator bound just before R24 (218), on the original
sequence and with the adjoint of the open-board propagation. -/
theorem return_norm218 (hb : 0<B) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,‖ret218 (W n s) B‖≤C := by
  obtain ⟨D',dp,i,h⟩ := r22_kernel_decay (m:=m) p a scale hd aspect
    (show 0≤2*B+1 by positivity)
  let f := fun t : ℝ => D'*(1+t)^(-((7:ℝ)/6))
  refine ⟨6*|(∫ t in Ioi (0:ℝ),f t)|,by positivity,?_⟩
  filter_upwards [h] with n v
  obtain ⟨_,_,v⟩ := v
  intro s
  rw [ret218,baseReturn218,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤6),
    integral_Icc_eq_integral_Ioc]
  exact mul_le_mul_of_nonneg_left ((open_tail205 p (a n) s le_rfl i
    (fun t ht => by positivity) v).trans (le_abs_self _)) (by norm_num)

end
end SlabHeat3D.EulerSum
