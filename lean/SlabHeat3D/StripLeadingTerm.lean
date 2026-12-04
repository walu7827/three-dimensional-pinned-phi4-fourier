import SlabHeat3D.StationaryStrip
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def leadingCost (s ℓ A C : ℝ) :=
  splitCost s*(8*s)^((1:ℝ)/2)*(A+ℓ*(C+8*s*(26/s)*A))

theorem leading_cost_nonneg {s ℓ A C : ℝ} (hs : 0<s) (hl : 0≤ℓ) (ha : 0≤A) (hc : 0≤C) :
    0≤leadingCost s ℓ A C := by
  unfold leadingCost splitCost
  positivity

theorem strip_leading {F : Direction → ℝ} {s t r A B C a b m : ℝ} {V : Set Direction}
    {o e n : Direction} {j : Bool} {g : ℝ → ℝ} {W : ℝ → ℝ → ℂ}
    (hab : a≤b) (ht : 1≤t) (hr : 0<r) (hs : 0<s) (ha : 0≤A) (hc : 0≤C)
    (h : OscPatch F s V e n j) (u : StripData F V o e n g a b r A B C W)
    (hm : |m|=8*s) (sign : ∀ x ∈ Icc a b, 1≤m*graphCurv F o e n g x) :
    IntervalIntegrable (stripWave t m r F o e n g W) volume a b ∧
    ‖∫ x in a..b, stripWave t m r F o e n g W x‖≤
      leadingCost s (b-a) A C*t^(-((3:ℝ)/4)) := by
  let w := curvatureWeight m (graphCurv F o e n g) (fun x => W x 0)
  let f := graphPhase F o e n g 0
  have pt : 0<t := by linarith
  have pos : 0<8*s := by positivity
  have ne : m≠0 := abs_pos.mp (hm.symm ▸ pos)
  have hk : 1≤8*s*|m⁻¹| := by rw [abs_inv,←hm,mul_inv_cancel₀ (abs_ne_zero.mpr ne)]
  have v (x) (hx : x ∈ Icc a b) :
      ContDiffAt ℝ 1 w x ∧ ‖w x‖≤A ∧ ‖deriv w x‖≤C+8*s*(26/s)*A := by
    have q := graph_curvature hs h u.graph hx
    exact curvature_weight_bound hm (sign x hx) q.2.2.1 (u.trace_smooth x hx)
      ((u.normal x hx).size 0 ⟨by linarith,hr.le⟩) (u.trace_slope x hx) q.2.2.2.2
  have sm := fun z hz => (h.jets z hz).smooth
  have p := graph_primitive hs pt h.toPatchType sm u.graph
  constructor
  · have c : ContinuousOn (fun x => osc t f x*w x) [[a,b]] := by
      rw [uIcc_of_le hab]
      exact (osc_cont p.1 t).mul (fun x hx => (v x hx).1.continuousAt.continuousWithinAt)
    exact c.intervalIntegrable.const_mul _
  have budget := line_budget_bound hab (v b (Set.right_mem_Icc.mpr hab)).2.1
    (fun x hx => (v x hx).2.2)
  have graph := (weight_primitive hab p.1 (fun x hx => (v x hx).1) p.2).trans
    (mul_le_mul_of_nonneg_left budget (osc_rate_nonneg (graph_mass_pos hs j) pt _))
  have normal := fresnel_size pt pos hk hr.le
  unfold stripWave
  rw [intervalIntegral.integral_const_mul,norm_mul]
  apply (mul_le_mul normal graph (norm_nonneg _) (osc_rate_nonneg pos pt _)).trans
  have eq : oscRate 2 (8*s) t=oscRate 2 1 t*(8*s)^((1:ℝ)/2) := by
    norm_num [oscRate]
    ring
  rw [eq]
  have l : 0≤(8*s)^((1:ℝ)/2)*(A+(b-a)*(C+8*s*(26/s)*A)) := by
    have := sub_nonneg.mpr hab
    positivity
  unfold leadingCost
  linarith only [mul_le_mul_of_nonneg_right (split_rate hs ht j) l]

end Dispersion

end
end SlabHeat3D
