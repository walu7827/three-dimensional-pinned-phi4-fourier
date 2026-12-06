import SlabHeat3D.Same220Static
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
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include ez in
theorem uniform_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : symmetricTensors (Jₙ n) (k+4),separated220 (W n s) D x.val →
      ‖residual_same220 p (a n) s x.val‖/Real.sqrt (slabVolume n (m n))≤ε n^2*t := by
  let F := Real.sqrt (2*((k+4).factorial:ℝ))
  have fp : 0≤F := Real.sqrt_nonneg _
  obtain ⟨u,up,pay⟩ := tune220 (2*F) tp
  have small := (ez.mul_const (((k+4:ℕ):ℝ)*staticCost203 ν*D)).eventually_le_const
    (show 0*(((k+4:ℕ):ℝ)*staticCost203 ν*D)<u by simpa using up)
  filter_upwards [eventually_gt_atTop 0,tiny220 ez (radius195 ν 1 (k+1)),
    tiny220 ez (Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)),small,
    diagonal_same220 (m:=m) p a ez (k+1) dp up] with n hn sm b c h
  intro s x hx
  obtain ⟨o,E,q,diag⟩ := diagonal_drift_second_line (n:=n) (M:=m n) (k:=k+3)
    p zero_le_one (a n) s (le_refl (k+4)) le_rfl sm
  refine (bound_same220 p (a n) s hn b diag x hx.1 (h s o E q diag x hx)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl c) (sq_nonneg (ε n))) fp).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left pay (sq_nonneg _))

end
end SlabHeat3D.EulerSum
