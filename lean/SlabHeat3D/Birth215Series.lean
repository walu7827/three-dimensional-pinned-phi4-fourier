import SlabHeat3D.Local215Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {J Y Z : Type} [Fintype J] [DecidableEq J] [Fintype Y] [Fintype Z]
local notation "G" => Matrix J J ℝ
variable {R : ℝ}

/-- Scalar time coefficient on one new leg of (216). -/
def term215 (m : ℕ) (u : ℝ) := (m.factorial:ℝ)⁻¹ * u^m

theorem term_sum215 (u : ℝ) : HasSum (fun m => term215 m u) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) u

theorem term_le215 {u B : ℝ} (b : |u|≤B) (m : ℕ) :
    |term215 m u|≤term215 m B := by
  rw [term215,term215,abs_mul,abs_of_nonneg (by positivity : 0≤(m.factorial:ℝ)⁻¹),abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b _) (by positivity)

theorem term_mul215 (m : ℕ) (u v : ℝ) :
    term215 m u*v^m=term215 m (u*v) := by rw [term215,term215,mul_pow,mul_assoc]

def partial215 (A : G) (N : ℕ) (u : ℝ) (i j : J) :=
  ∑ m ∈ Finset.range N,term215 m u*(A^m) i j

theorem partial_limit215 (A : G) (u : ℝ) (i j : J) :
    Tendsto (fun N => partial215 A N u i j) atTop (𝓝 (NormedSpace.exp (u • A) i j)) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (u • A)).tendsto_sum_nat
  have g := (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).tendsto _).comp h
  change Tendsto (fun N => (∑ m ∈ Finset.range N,(m.factorial:ℝ)⁻¹ • (u • A)^m) i j)
    atTop (𝓝 (NormedSpace.exp (u • A) i j)) at g
  simpa only [partial215,Matrix.sum_apply,smul_pow,Matrix.smul_apply,smul_eq_mul,
    term215,mul_assoc] using g

theorem pow_bound215 (A : G) (m : ℕ) : ‖A^m‖≤‖A‖^m := by
  cases isEmpty_or_nonempty J with
  | inl h => rw [Subsingleton.elim (A^m) 0,norm_zero]; positivity
  | inr h => exact norm_pow_le A m

theorem partial_bound215 (A : G) {B u : ℝ} (b : |u|≤B) (N : ℕ) (i j : J) :
    |partial215 A N u i j|≤Real.exp (B*‖A‖) := by
  have bp := (abs_nonneg u).trans b
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => ?_).trans
    ((term_sum215 (B*‖A‖)).summable.sum_le_tsum (Finset.range N)
      (fun m _ => by unfold term215; positivity) |>.trans_eq (term_sum215 _).tsum_eq))
  rw [abs_mul,←term_mul215]
  exact mul_le_mul (term_le215 b m) (entry192 (by positivity) (array192 (pow_bound215 A m)) i j)
    (abs_nonneg _) (by unfold term215; positivity)

end
end SlabHeat3D.EulerSum
