import SlabHeat3D.IncrementEnergy
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- A continuous scalar observation tested against arbitrary step weights.
Choosing its left endpoint values recovers the sharp integral of its square. -/
theorem grid_test_square {c : ℝ → ℝ} (hc : Continuous c) (T : ℝ≥0) {C : ℝ}
    (h : ∀ (u : ℕ → ℝ≥0), Monotone u → ∀ (w : ℕ → ℝ) (N : ℕ),
      (∑ i ∈ Finset.range N, (2*w i*(∫ r in (u i:ℝ)..(u (i+1):ℝ), c r)-
        w i^2*((u (i+1):ℝ)-u i))) ≤ C) :
    (∫ r in (0:ℝ)..(T:ℝ), c r^2) ≤ C := by
  apply le_of_forall_pos_le_add
  intro e he
  let b := Real.sqrt (e/((T:ℝ)+1))
  have hb : 0<b := by unfold b; positivity
  obtain ⟨δ,hd,k⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=(T:ℝ))).uniformContinuousOn_of_continuous hc.continuousOn) b hb
  obtain ⟨N,hN,hδ⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const hd)).exists
  let u := uniformHeatGrid T N
  let v := fun i => (u i:ℝ)
  have hm : Monotone v := fun i j hij => by exact_mod_cast u.monotone hij
  have a : v 0=0 := by simp [v,u,uniformHeatGrid]
  have d : v N=T := by
    have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    simp [v,u,uniformHeatGrid]
    field_simp
  have cell (i : ℕ) (hi : i∈Finset.range N) :
      (∫ r in v i..v (i+1), c r^2) ≤
        (2*c (v i)*(∫ r in v i..v (i+1), c r)-c (v i)^2*(v (i+1)-v i))+
        b^2*(v (i+1)-v i) := by
    have hj := hm (Nat.le_succ i)
    have hu := hm (show i+1≤N from Finset.mem_range.mp hi)
    have hv := hm (Nat.zero_le i)
    have len : v (i+1)-v i=(T:ℝ)/N := by simp [v,u,uniformHeatGrid]; ring
    have g : Continuous (fun r => 2*c (v i)*c r-(c (v i)^2-b^2)) := by fun_prop
    calc
      _ ≤ ∫ r in v i..v (i+1), (2*c (v i)*c r-(c (v i)^2-b^2)) := by
        apply intervalIntegral.integral_mono_on hj ((hc.pow 2).intervalIntegrable ..)
          (g.intervalIntegrable ..)
        intro r hr
        rw [a] at hv
        rw [d] at hu
        have l : dist r (v i)<δ := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
          exact (sub_le_sub hr.2 (le_refl (v i))).trans_lt (len.trans_lt hδ)
        have m := k r (show r∈Icc (0:ℝ) T from ⟨hv.trans hr.1,hr.2.trans hu⟩)
          (v i) (show v i∈Icc (0:ℝ) T from ⟨hv,hj.trans hu⟩) l
        rw [Real.dist_eq] at m
        have o := pow_le_pow_left₀ (abs_nonneg _) m.le 2
        rw [sq_abs] at o
        linarith
      _ = _ := by
        rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun r => 2*c (v i)*c r) volume (v i) (v (i+1)) from
          (continuous_const.mul hc).intervalIntegrable ..)
          intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
          smul_eq_mul]
        ring
  have l := Finset.sum_le_sum cell
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=v)
    (fun i _ => (hc.pow 2).intervalIntegrable _ _),Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_range_sub v,a,d,sub_zero] at l
  refine l.trans (add_le_add (h u u.monotone (fun i => c (v i)) N) ?_)
  have e' : b^2=e/((T:ℝ)+1) := Real.sq_sqrt (by positivity)
  rw [e',div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)


end
end SlabHeat3D
