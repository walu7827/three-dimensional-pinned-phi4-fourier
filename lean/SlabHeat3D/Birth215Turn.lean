import SlabHeat3D.Birth215Limit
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
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- R24 §4 before (216). Pull each operator power outside the integral
and put its scalar time coefficient into the old square estimate.
Only exp(B ‖A‖) is spent on this leg. -/
theorem timeBound215.turn (e : Y ≃ J × Z) (A : G) {v : ℝ → ℝ} (cv : Continuous v)
    {B : ℝ} (bp : 0≤B) (b : ∀ t ∈ Icc (0:ℝ) R,|v t|≤B)
    {F : Y → ℝ → ℂ} {D : ℝ} (h : timeBound215 R F D) :
    timeBound215 R (turn215 e A v F) (Real.exp (B*‖A‖)*D) := by
  refine ⟨turn_integrable215 e A cv h.1,?_⟩
  intro g cg H hp hg
  let f := fun y t => (g t:ℂ)*F y t
  let x := fun m y => ∫ t,(term215 m (v t):ℂ)*f y t ∂μ
  let z := fun m => leg215 e (A^m) (x m)
  have bound (m : ℕ) : cLength (z m)≤term215 m (B*‖A‖)*(H*D) := by
    have t0 : 0≤term215 m B := by unfold term215; positivity
    have w := h.2 (fun t => term215 m (v t)*g t)
      (by unfold term215; fun_prop) (term215 m B*H) (mul_nonneg t0 hp) (by
        intro t ht
        rw [abs_mul]
        exact mul_le_mul (term_le215 (b t ht) m) (hg t ht) (abs_nonneg _) t0)
    simp only [Complex.ofReal_mul,mul_assoc] at w
    refine (leg_bound215 e (A^m) (x m)).trans
      ((mul_le_mul (pow_bound215 A m) w (coeff_nonneg _) (by positivity)).trans_eq ?_)
    rw [←term_mul215]
    ac_rfl
  have lim (y : Y) : Tendsto (fun N => ∑ m ∈ Finset.range N,z m y) atTop
      (𝓝 (∫ t,(g t:ℂ)*turn215 e A v F y t ∂μ)) := by
    have q := leg_limit215 e A cv b (F:=f) (fun i => mul_time215 (h.1 i) cg) y
    suffices eq : (∫ t,turn215 e A v f y t ∂μ)=(∫ t,(g t:ℂ)*turn215 e A v F y t ∂μ) by
      rw [←eq]; exact q
    apply integral_congr_ae; filter_upwards with t
    simp only [turn215,leg215,f,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  have l := (tendsto_finset_sum univ fun y _ => (lim y).norm.pow 2).sqrt
  rw [mul_left_comm]
  apply le_of_tendsto_of_tendsto' l ((term_sum215 (B*‖A‖)).tendsto_sum_nat.mul_const (H*D))
  intro N
  change cLength (fun y => ∑ m ∈ Finset.range N,z m y)≤_
  rw [show (fun y => ∑ m ∈ Finset.range N,z m y)=∑ m ∈ Finset.range N,z m by
        funext y; rw [Finset.sum_apply],coeff_length,WithLp.toLp_sum,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => (coeff_length _).symm.le.trans (bound m))

end
end SlabHeat3D.EulerSum
