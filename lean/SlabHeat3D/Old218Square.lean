import SlabHeat3D.Harm219Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- The old pair in (216) retains the delayed reading inside the
square integral. Its normalized square is bounded by the same
vanishing mean as (217), since the delay lies in [0,1]. -/
theorem square_old218 {n : ℕ} (hn : 0<n) {B R Y : ℝ} (win : R≤(n:ℝ)*B)
    {w : ℝ → ℝ} (cw : Continuous w) (unit : ∀ t ∈ Icc (0:ℝ) R,|w t|≤1) :
    (∫ t in Icc (0:ℝ) R,(w t*(Y*delay193 t/Real.sqrt n))^2)≤Y^2*mean217 B n := by
  have np : 0<(n:ℝ) := by positivity
  have cd (r : ℝ) : ContinuousOn delay193 (Icc (0:ℝ) r) := by
    simpa using delay193_on (R:=r) (le_refl 0)
  have i : ContinuousOn (fun t => (w t*(Y*delay193 t/Real.sqrt n))^2) (Icc (0:ℝ) R) :=
    (cw.continuousOn.mul ((continuousOn_const.mul (cd R)).div_const (Real.sqrt n))).pow 2
  have sub : Icc (0:ℝ) R ⊆ Icc 0 ((n:ℝ)*B) := Icc_subset_Icc le_rfl win
  have le : (∫ t in Icc (0:ℝ) R,delay193 t)≤∫ t in Icc (0:ℝ) ((n:ℝ)*B),delay193 t := by
    apply setIntegral_mono_set ((cd _).integrableOn_compact isCompact_Icc) _ (ae_of_all _ fun _ => @sub _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (delay193_pos ht.1).le
  rw [mean217,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
  rw [←integral_const_mul]
  apply setIntegral_mono_on (i.integrableOn_compact isCompact_Icc)
    (((cd R).integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc
  intro t ht
  have d := (delay193_pos ht.1).le
  have u : delay193 t≤1 := by simpa [delay193] using delay193_anti (le_refl 0) ht.1
  have g := pow_le_one₀ (abs_nonneg _) (unit t ht) (n:=2)
  rw [sq_abs] at g
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt np.le]
  refine (mul_le_of_le_one_left (by positivity) g).trans ?_
  rw [div_eq_mul_inv,mul_right_comm (Y^2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg d (sub_nonneg.mpr u)]) (by positivity)

end
end SlabHeat3D.EulerSum
