import SlabHeat3D.BubbleMoments
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
def crossingWeight (z : ℝ × ℝ) := (1+|z.1-z.2|)^(-((7:ℝ)/6))

theorem crossing_weight_cont : Continuous crossingWeight :=
  (continuous_const.add (continuous_fst.sub continuous_snd).abs).rpow continuous_const
    (fun z => Or.inl (show (1:ℝ)+|z.1-z.2|≠0 by positivity))

theorem crossing_weight_row {R s : ℝ} (hs : s ∈ Icc (0:ℝ) R) :
    (∫ t in Icc (0:ℝ) R,crossingWeight (s,t))≤12 := by
  let f := fun x : ℝ => (1+x)^(-((7:ℝ)/6))
  have cost (L : ℝ) (h : 0≤L) : (∫ t in (0:ℝ)..L,f t)≤6 := by
    unfold f; rw [moment_zero_integral h]
    have p : 0≤(1+L)^(-((1:ℝ)/6)) := by positivity
    linarith
  have c : Continuous (fun t => crossingWeight (s,t)) :=
    crossing_weight_cont.comp (continuous_const.prodMk continuous_id)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hs.1.trans hs.2),
    ←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
      (c.intervalIntegrable s R)]
  have l : (∫ t in (0:ℝ)..s,crossingWeight (s,t))=∫ t in (0:ℝ)..s,f t := by
    rw [intervalIntegral.integral_congr (g:=fun t => f (s-t)) ?_,
      intervalIntegral.integral_comp_sub_left f,sub_self,sub_zero]
    rw [uIcc_of_le hs.1]
    intro t ht; simp [crossingWeight,f,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have r : (∫ t in s..R,crossingWeight (s,t))=∫ t in (0:ℝ)..R-s,f t := by
    rw [intervalIntegral.integral_congr (g:=fun t => f (t-s)) ?_,
      intervalIntegral.integral_comp_sub_right f,sub_self]
    rw [uIcc_of_le hs.2]
    intro t ht; simp [crossingWeight,f,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  rw [l,r]
  linarith only [cost s hs.1,cost (R-s) (sub_nonneg.mpr hs.2)]
end
end SlabHeat3D
