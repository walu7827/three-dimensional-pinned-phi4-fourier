import SlabHeat3D.FirstCollisionLocalForm
import SlabHeat3D.ReferenceApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem eventually_band {a b : ℕ → ℝ} {A B y : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (u : y≠A) (v : y≠B) :
    ∀ᶠ n in atTop,y ∈ Set.Ioc (a n) (b n) ↔ y ∈ Set.Ioc A B := by
  have l : ∀ᶠ n in atTop,a n<y ↔ A<y := by
    rcases lt_or_gt_of_ne u with h|h
    · exact (ha.eventually (lt_mem_nhds h)).mono fun _ t => iff_of_false
        (not_lt.mpr (le_of_lt t)) (not_lt.mpr h.le)
    · exact (ha.eventually (gt_mem_nhds h)).mono fun _ t => iff_of_true t h
  have r : ∀ᶠ n in atTop,y≤b n ↔ y≤B := by
    rcases lt_or_gt_of_ne v with h|h
    · exact (hb.eventually (lt_mem_nhds h)).mono fun _ t => iff_of_true (le_of_lt t) h.le
    · exact (hb.eventually (gt_mem_nhds h)).mono fun _ t => iff_of_false
        (not_le.mpr t) (not_le.mpr h)
  exact (l.and r).mono fun _ h => and_congr h.1 h.2

/-- The moving endpoints in R6 §5. The two exceptional y values have
zero Lebesgue measure, including when the limiting interval collapses. -/
theorem clock_moving_band {a b : ℕ → ℝ} {A B : ℝ} (ab : A≤B)
    (order : ∀ n,a n≤b n) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (m : ∀ n,Measurable (f n))
    {D : ℝ} (d : ∀ n y,‖f n y‖≤D) (t : ∀ y,Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    Tendsto (fun n => ∫ y in a n..b n,(middleWeight y:ℂ)*f n y) atTop
      (𝓝 (∫ y in A..B,(middleWeight y:ℂ)*g y)) := by
  let K := Set.Icc (A-1) (B+1)
  have w : Continuous middleWeight := by unfold middleWeight; fun_prop
  have fin : Integrable (K.indicator (fun y => |middleWeight y| * D)) volume :=
    ((w.abs.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  simp_rw [intervalIntegral.integral_of_le ab]
  have eq (n) : (∫ y in a n..b n,(middleWeight y:ℂ)*f n y)=
      ∫ y,(Set.Ioc (a n) (b n)).indicator (fun y => (middleWeight y:ℂ)*f n y) y := by
    rw [intervalIntegral.integral_of_le (order n),integral_indicator measurableSet_Ioc]
  simp_rw [eq]
  rw [←integral_indicator measurableSet_Ioc]
  apply tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ fin
  · have ne (x : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ),y≠x := by simp [ae_iff]
    filter_upwards [ne A,ne B] with y u v
    by_cases h : y ∈ Set.Ioc A B
    · rw [Set.indicator_of_mem h]
      apply ((t y).const_mul (middleWeight y:ℂ)).congr'
      filter_upwards [eventually_band ha hb u v] with n hn
      rw [Set.indicator_of_mem (hn.mpr h)]
    · rw [Set.indicator_of_notMem h]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_band ha hb u v] with n hn
      rw [Set.indicator_of_notMem (mt hn.mp h)]
  · exact Eventually.of_forall fun n => (((Complex.continuous_ofReal.comp w).measurable.mul
      (m n)).indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [ha.eventually (lt_mem_nhds (show A-1<A by linarith)),
      hb.eventually (gt_mem_nhds (show B<B+1 by linarith))] with n lo hi
    filter_upwards with y
    by_cases h : y ∈ Set.Ioc (a n) (b n)
    · have k : y ∈ K := ⟨(lt_trans lo h.1).le,h.2.trans (le_of_lt hi)⟩
      rw [Set.indicator_of_mem h,Set.indicator_of_mem k,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (d n y) (abs_nonneg _)
    · rw [Set.indicator_of_notMem h,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
        ((norm_nonneg _).trans (d n y))) _

end
end SlabHeat3D
