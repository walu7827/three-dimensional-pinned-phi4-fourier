import SlabHeat3D.StableShear
import SlabHeat3D.PatchNormal
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- The order is fixed on the patch, including when the graph depends
on the normal level. -/
def orderBound (j : Bool) (s : ℝ) (φ : ℝ → ℝ) : Prop :=
  if j then 1/16≤|s*deriv (deriv (deriv φ)) 0|
  else 1/512≤|s*deriv (deriv (deriv (deriv φ))) 0|

theorem order_from_test {F : Direction → ℝ} {s : ℝ} {y e n : Direction} {b : ℝ → ℝ}
    (hs : 0<s) (h : JetComparison F s y (1/1024)) (a : GoodNormal F s y e n)
    (g : NormalLevel F y e n b) (j : Bool) (k : 3/32≤|testCubic e n j (deriv b 0)|) :
    orderBound j s (levelPhase F y e n b) := by
  obtain ⟨p,c,q⟩ := level_at_origin h.smooth g (normal_nonzero a)
  have hp : |deriv b 0|≤24 := p.symm ▸ normal_slope a hs
  let d := e+deriv b 0 • n
  obtain ⟨hn,hd⟩ := shear_size a.axes hp
  have keep {x z : ℝ} (v : |x-z|≤1/1024) (l : 3/32≤|z|) : 1/16≤|x| := by
    linarith only [v,l,abs_sub_abs_le_abs_sub z x,abs_sub_comm z x]
  cases j
  · change 1/512≤|s*deriv (deriv (deriv (deriv (levelPhase F y e n b)))) 0|
    rw [q]
    have nz := normal_nonzero a
    have eq : s*(tensor4 F y d d d d-3*(tensor3 F y d d n)^2/hess F y n n)=
        s*tensor4 F y d d d d-3*(s*tensor3 F y n d d)^2/(s*hess F y n n) := by
      rw [tensor_swap_inner h.smooth d d n,tensor_swap_outer h.smooth d n d]
      field_simp
    rw [eq]
    have m := keep (h.cubic n d hn hd) k
    exact (corrected_gap (C := 0) (mul_ne_zero hs.ne' nz) a.upper
      (h.quartic d hd) (Or.inr m)).resolve_left (by norm_num)
  · change 1/16≤|s*deriv (deriv (deriv (levelPhase F y e n b))) 0|
    rw [c]
    exact keep (h.cubic d d hd hd) k

def uniformOrders (F : Direction → ℝ) (s ρ : ℝ) : Prop :=
  ∀ y : Direction, ‖y‖≤2 → ∃ (e n : Direction) (j : Bool),
    ∀ z : Direction, ‖z‖≤2 → ‖z-y‖≤ρ →
      GoodNormal F s z e n ∧ (∃ b, NormalLevel F z e n b) ∧
      ∀ b, NormalLevel F z e n b → orderBound j s (levelPhase F z e n b)

theorem uniform_orders_of_comparison :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction) (u : Control),
      0<s → OnFixedBox f s c u ρ →
      let F := zoomPhase f u (c u) (innerRadius f s c u)
      (∀ z : Direction, ‖z‖≤2 → JetComparison F s z (1/1024)) → uniformOrders F s ρ := by
  obtain ⟨δ,hd,sel⟩ := common_shear_radius
  let ρ := min (1/16) (δ/400)
  have r : ρ≤1/16 := min_le_left _ _
  have t : ρ≤δ/400 := min_le_right _ _
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  intro f s c u hs h F jets y hy
  obtain ⟨e,n,a,axes,lo,hi,approx⟩ := model_axis h.1 hy
  let b := -y.2
  have lb : |b|≤2 := by rw [show b= -y.2 from rfl,abs_neg]; exact (norm_snd_le _).trans hy
  have p : |-b/a|≤24 := by
    rw [abs_div,abs_neg,div_le_iff₀ (by linarith : 0 < |a|)]
    linarith
  obtain ⟨j,test⟩ := sel e n axes _ p
  refine ⟨e,n,j,?_⟩
  intro z hz near
  obtain ⟨x,w,g,k⟩ := h.2 z hz
  obtain ⟨i,l⟩ := approx (hess F z) s ρ z near x w g k
  obtain ⟨low,up,mix,_,close⟩ := stable_quotient lo lb hi
    (by linarith only [r] : 2*ρ≤1/8) i l
  have good : GoodNormal F s z e n := ⟨axes,low,up,mix⟩
  have sm := (jets z hz).smooth
  refine ⟨good,normal_level_exists sm (normal_nonzero good) e,?_⟩
  intro v hv
  have slope := (level_at_origin sm hv (normal_nonzero good)).1
  apply order_from_test hs (jets z hz) good hv
  rw [slope]
  apply test _ (normal_slope good hs)
  have eq : -(s*hess F z e n)/(s*hess F z n n)= -(hess F z e n)/hess F z n n := by
    rw [neg_div,neg_div,mul_div_mul_left _ _ hs.ne']
  rw [eq] at close
  exact close.trans (by linarith only [t])

end Dispersion

end
end SlabHeat3D
