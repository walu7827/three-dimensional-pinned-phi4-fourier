import SlabHeat3D.DensityInput
import SlabHeat3D.ShortLayerSum
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {ν B A H L G : ℝ} {n : ℕ}

/-- R20 (179) with the bounded first time weight of R21 §5. The
first window is [0,Bn] with timeSize at most sqrt U, as for a
unit test extended by zero. The full source still ends at Bn. -/
theorem short_weighted_estimate (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 0≤H) {δ : ℝ} (hd : 0<δ) (lt : δ<1) (m : ℕ) :
    ∃ c : ℝ,∀ᶠ n : ℕ in atTop,∀ x : DensityInput ν B A H L G n,
      ∀ w : ℝ → ℂ,MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (B*n)),‖w t‖≤1) →
      timeSize (B*n) w≤Real.sqrt (shortEnd δ n) →
      ‖∫ t in Icc (0:ℝ) (B*n),w t*x.density hν t‖≤
        L*(Real.sqrt B*(Real.sqrt 2*G))*shortCost c H δ m n := by
  obtain ⟨E,c,C,ep,_,_,_,p⟩ := macro_density_sum hν hb ha
  refine ⟨c,?_⟩
  filter_upwards [eventually_gt_atTop 0,growing_coupling_small ep H,
    fixed_degree_small C H (m+1),short_windows_total B hd m] with n hn small degree total
  intro x w hw unit size
  letI := x.inst
  let R := shortWindows (B*n) (shortDuration δ n)
  have eq (i : ℕ) (hi : i ∈ Set.Ico 1 (m+1)) : R i=shortDuration δ n := by
    cases i with
    | zero => exact False.elim (by have := hi.1; omega)
    | succ => rfl
  obtain ⟨_,e⟩ := p n x.M hn x.aspect x.ε x.he (small x.ε x.scale) x.hs (m+1) R w x.b
    (Nat.succ_pos _) (degree x.ε x.scale) rfl total
    (fun i hi => (short_duration_one hn lt).trans_eq (eq i hi).symm)
    (fun i hi j hj _ => le_of_eq ((eq j hj).trans (eq i hi).symm))
    hw x.ib x.kernel x.s x.v G x.ms x.nonneg x.hv gp x.op
  rw [x.density_eq hν hb hn hw]
  apply e.trans
  have cost := short_cost_bound (B*n) c m hn hd x.he x.scale size
    (mark_integral_le (by positivity : 0≤B*n) hw unit)
  have pos : 0≤shortCost c H δ m n := by
    unfold shortCost shortRatio layerFactor
    dsimp only
    positivity
  have bi : 0≤∫ η,‖x.b η‖ := integral_nonneg fun _ => norm_nonneg _
  rw [mul_assoc L, mul_assoc (Real.sqrt B),mul_comm (Real.sqrt 2*G)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cost (by positivity : 0≤Real.sqrt 2*G))
    (Real.sqrt_nonneg _)) bi).trans
    (mul_le_mul x.mass (mul_le_mul_of_nonneg_right (source_time_scale hb.le n)
      (by positivity)) (by positivity) lp)

end
end SlabHeat3D
