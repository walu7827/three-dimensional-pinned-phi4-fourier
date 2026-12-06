import SlabHeat3D.NonstationaryParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter Set

def AngleDecay (a : AngularPoint → ℂ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ u t, 0<t → Integrable (angleWave u t a) ∧
    ‖∫ y, angleWave u t a y‖≤C*t^(-((7:ℝ)/6))

theorem AwaySlope.decay_two {a : AngularPoint → ℂ} {d : RealTriple}
    (h : AwaySlope d a) (sm : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0<C ∧ ∀ u t, 0<t → t^2*‖∫ y, angleWave u t a y‖≤C := by
  have s : ContDiff ℝ 1 (slopeD d a) := h.smooth_next sm (by norm_num)
  have c := (h.next.smooth_next s (show (0:WithTop ℕ∞)+1≤1 by simp)).continuous
  obtain ⟨C,p,b⟩ := compact_angle_bound h.next.next.compact c
  refine ⟨C,p,?_⟩
  intro u t ht
  have k := b u t
  rw [slope_parts h.next s,slope_parts h (sm.of_le (by norm_num))] at k
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at k
  rw [sq,mul_assoc]
  exact k

theorem AwaySlope.decay {a : AngularPoint → ℂ} {d : RealTriple}
    (h : AwaySlope d a) (sm : ContDiff ℝ 2 a) : AngleDecay a := by
  obtain ⟨B,bp,short⟩ := compact_angle_bound h.compact sm.continuous
  obtain ⟨C,cp,long⟩ := h.decay_two sm
  refine ⟨B+C,add_pos bp cp,?_⟩
  intro u t ht
  refine ⟨compact_angle_integrable h.compact sm.continuous u t,?_⟩
  rcases le_total t 1 with s|l
  · have p : 1≤t^(-((7:ℝ)/6)) := by
      simpa using Real.rpow_le_rpow_of_nonpos ht s (by norm_num : -((7:ℝ)/6)≤0)
    exact (short u t).trans ((le_add_of_nonneg_right cp.le).trans
      (le_mul_of_one_le_right (add_pos bp cp).le p))
  have k : t^(-(2:ℝ))≤t^(-((7:ℝ)/6)) := Real.rpow_le_rpow_of_exponent_le l (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left k (add_pos bp cp).le)
  rw [Real.rpow_neg ht.le,Real.rpow_two,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (long u t ht).trans (le_add_of_nonneg_left bp.le)

theorem local_angle_decay (p : AngularPoint) (hm : 0<p.1.1) :
    ∃ η : ℝ, 0<η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball p η → AngleDecay a := by
  by_cases hv : Stationary p.1.1 p.1.2 p.2
  · exact stationary_angle_decay hm hv
  unfold Stationary at hv
  push Not at hv
  obtain ⟨d,nd⟩ := hv
  have m : ∀ᶠ x in 𝓝 p, 0<x.1.1 :=
    continuousAt_const.eventually_lt continuousAt_fst.fst hm
  obtain ⟨η,k,near⟩ := Metric.eventually_nhds_iff.mp
    (m.and ((joint_first hm d).continuousAt.eventually_ne nd))
  refine ⟨η,k,?_⟩
  intro a sm sub
  have cp : HasCompactSupport a := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (sub.trans Metric.ball_subset_closedBall)
  have h : AwaySlope d a := ⟨cp,fun _ hp => near (Metric.mem_ball.mp (sub hp))⟩
  exact h.decay (sm.of_le (by norm_num))
end Dispersion

end
end SlabHeat3D
