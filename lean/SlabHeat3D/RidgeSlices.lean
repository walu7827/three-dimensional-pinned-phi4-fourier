import SlabHeat3D.PlaneParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

variable {b : Control} {z e d k : RealTriple} {g : LinePoint → Direction}
  {n : ℕ} {δ M K : ℝ} {w : AngularPoint → ℂ}

def ridgeLine (f : LinePoint → ℝ) (w : AngularPoint → ℂ) (u : Control) (t : ℝ) (x : Direction) :=
  ∫ s : ℝ, carrier t (f (u,s))*w (u,s,x)

theorem ridge_slices (a : RidgeEstimate b z e d k g n δ M K)
    (h : RidgeBox b δ (ridgePhase z e d k g) w) (sm : ContDiff ℝ 1 w) :
    ∃ C : ℝ, 0<C ∧ ∀ u t, 0<t → ∀ x, ‖ridgeLine (ridgePhase z e d k g) w u t x‖≤
      C*t^(-((1:ℝ)/6)) := by
  obtain ⟨B,q⟩ := h.compact.exists_bound_of_continuous sm.continuous
  obtain ⟨D,r⟩ := (h.compact.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv one_ne_zero)
  have hd := a.positive.1
  have hk := a.positive.2.2
  let A := 1+|B|+|D|
  have pa : 0<A := by unfold A; positivity
  let C := K*(A+2*δ*A)+2*δ*A
  have pc : 0<C := by unfold C; positivity
  refine ⟨C,pc,?_⟩
  intro u t ht x
  have pow : 0<t^(-((1:ℝ)/6)) := by positivity
  by_cases good : dist u b≤δ
  swap
  · have zero (s : ℝ) : w (u,s,x)=0 := h.out (fun p => good p.1.le)
    simp only [ridgeLine,zero,mul_zero,integral_zero,norm_zero]
    exact (mul_pos pc pow).le
  let W := fun s => w (u,s,x)
  have s : ContDiff ℝ 1 W := sm.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have bnd (y) : ‖W y‖≤A := by
    unfold W A
    linarith only [q (u,y,x),le_abs_self B,abs_nonneg D]
  have der (y) : ‖deriv W y‖≤A := by
    have p : HasDerivAt (fun s : ℝ => (u,s,x)) (0,1,0) y :=
      (hasDerivAt_const y u).prodMk ((hasDerivAt_id' y).prodMk (hasDerivAt_const y x))
    have i := (sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y p
    unfold W
    erw [i.deriv]
    apply ((fderiv ℝ w (u,y,x)).le_opNorm _).trans
    rw [show ‖((0,1,0) : AngularPoint)‖=1 by simp [Prod.norm_def],mul_one]
    unfold A
    linarith only [r (u,y,x),le_abs_self D,abs_nonneg B]
  have le : -δ≤δ := by linarith
  unfold ridgeLine
  rw [restrict_line hd.le (by
    intro y hy
    rw [h.out (p := (u,y,x)) (fun p => hy.not_ge p.2.1.le),mul_zero])]
  rcases le_total 1 t with big|small
  · apply (a.integral u good _ _ t le_rfl le le_rfl big W (fun _ _ => s.contDiffAt)).trans
    have v := line_budget_bound (w := W) le (bnd δ) (fun y _ => der y)
    apply (mul_le_mul_of_nonneg_left v (mul_pos hk pow).le).trans
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ pow.le
    unfold C
    nlinarith only [mul_pos hd pa]
  have p : 1≤t^(-((1:ℝ)/6)) := by
    simpa using Real.rpow_le_rpow_of_nonpos ht small (by norm_num : -((1:ℝ)/6)≤0)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) (by
    intro y _
    rw [norm_mul,carrier_unit,one_mul]
    exact bnd y)).trans
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  apply le_trans _ (le_mul_of_one_le_right pc.le p)
  unfold C
  have pos : 0<K*(A+2*δ*A) := by positivity
  linarith
end Dispersion

end
end SlabHeat3D
