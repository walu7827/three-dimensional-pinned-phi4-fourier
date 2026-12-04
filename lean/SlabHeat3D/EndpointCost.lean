import SlabHeat3D.ClockTesting
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- Trace estimate in the same Hilbert norm used in (212). -/
theorem endpoint_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Z D : ℝ → E} {B : ℝ} (hb : 0≤B)
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B))
    (h : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    {t : ℝ} (ht : t∈Icc 0 B) :
    B*‖Z t‖^2 ≤ 2*(∫ r in (0:ℝ)..B, ‖Z r‖^2)+2*B^2*(∫ r in (0:ℝ)..B, ‖D r‖^2) := by
  obtain ⟨f,a,b⟩ := exists_dual_vector'' ℂ (Z t)
  have m (x : E) : ‖f x‖ ≤ ‖x‖ :=
    (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) a)
  have q {Y : ℝ → E} (y : ContinuousOn Y (Icc 0 B)) :
      (∫ r in (0:ℝ)..B, ‖f (Y r)‖^2) ≤ ∫ r in (0:ℝ)..B, ‖Y r‖^2 :=
    intervalIntegral.integral_mono_on hb
      (((f.continuous.comp_continuousOn y).norm.pow 2).intervalIntegrable_of_Icc hb)
      ((y.norm.pow 2).intervalIntegrable_of_Icc hb)
      (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (m (Y r)) 2)
  have e (u v : ℝ) (hu : 0≤u) (huv : u≤v) (hv : v≤B) :
      (∫ r in u..v, f (D r))=f (Z v)-f (Z u) := by
    have sub := Icc_subset_Icc hu hv
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (f.continuous.comp_continuousOn (z.mono sub)) ?_
      ((f.continuous.comp_continuousOn (d.mono sub)).intervalIntegrable_of_Icc huv)
    intro r hr
    exact (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (h r
      ⟨hu.trans_lt hr.1,hr.2.trans_le hv⟩)
  have k := time_point_bound hb (f.continuous.comp_continuousOn z)
    (segment_l2 hb (f.continuous.comp_continuousOn d)) e ht
  simp only [Function.comp_apply,b] at k
  rw [RCLike.norm_ofReal,abs_norm] at k
  exact k.trans (add_le_add (mul_le_mul_of_nonneg_left (q z) (by norm_num))
    (mul_le_mul_of_nonneg_left (q d) (by positivity)))

theorem three_term_square (a b c : ℂ) :
    ‖a-(b-c)‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := (norm_sub_le a (b-c)).trans (add_le_add le_rfl (norm_sub_le b c))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)])


end
end SlabHeat3D
