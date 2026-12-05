import SlabHeat3D.TimeDensityBounds
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {ι : Type*} [Fintype ι]
local notation "d" => (Fintype.card ι:ℝ)

theorem finite_density_estimates {a b K : ℝ}
    (z : ι → ℂ) (hz : ∀ i,‖z i‖≤K)
    (j : ι → ℝ → ℂ) (cj : ∀ i,Continuous (j i)) :
    let f := fun t => ∑ i,z i*j i t
    (∫ t in Icc a b,‖f t‖)≤K*∑ i,∫ t in Icc a b,‖j i t‖ ∧
    (∫ t in Icc a b,‖f t‖^2)≤K^2*d*∑ i,∫ t in Icc a b,‖j i t‖^2 := by
  intro f
  have c : Continuous f := by unfold f; fun_prop
  have p (t) : ‖f t‖≤K*∑ i,‖j i t‖ := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _)
  constructor
  · rw [←integral_finset_sum _ (fun i _ => (cj i).norm.continuousOn.integrableOn_compact
        (isCompact_Icc (a:=a) (b:=b)) (μ:=volume)),←integral_const_mul]
    exact integral_mono (c.norm.continuousOn.integrableOn_compact isCompact_Icc)
      ((show Continuous (fun t => K*∑ i,‖j i t‖) by fun_prop).continuousOn.integrableOn_compact
        isCompact_Icc) p
  · rw [←integral_finset_sum _ (fun i _ => ((cj i).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc (a:=a) (b:=b)) (μ:=volume)),←integral_const_mul]
    apply integral_mono ((c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((show Continuous (fun t => K^2*d*∑ i,‖j i t‖^2) by fun_prop).continuousOn.integrableOn_compact
        isCompact_Icc)
    intro t
    apply (pow_le_pow_left₀ (norm_nonneg _) (p t) 2).trans
    dsimp only
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖j i t‖)

theorem finite_time_bounds {B C e K : ℝ} {n : ℕ} (kp : 0≤K)
    (z : ι → ℂ) (hz : ∀ i,‖z i‖≤K)
    (j : ι → ℝ → ℂ) (h : ∀ i,TimeDensityBounds B n C e (j i)) :
    TimeDensityBounds B n (K*d*C) (K*d*e) (fun t => ∑ i,z i*j i t) := by
  have c := fun i => (h i).cont
  constructor
  · fun_prop
  · apply (finite_density_estimates z hz j c).1.trans
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => (h i).short)) kp).trans_eq
    simp [mul_assoc]
  · apply (finite_density_estimates z hz j c).2.trans
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => (h i).long))
      (by positivity : 0≤K^2*d)).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring

end
end SlabHeat3D
