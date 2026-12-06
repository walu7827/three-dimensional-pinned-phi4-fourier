import SlabHeat3D.GraphCurvature
import SlabHeat3D.CurvatureWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

/-- Coordinates are tangential position and displacement from the normal
stationary graph. W includes any cutoffs. Only first derivatives are charged. -/
structure StripData (F : Direction → ℝ) (V : Set Direction) (o e n : Direction)
    (g : ℝ → ℝ) (a b r A B C : ℝ) (W : ℝ → ℝ → ℂ) : Prop where
  graph : LevelSegment F V o e n g 0 a b
  inside : ∀ x ∈ Icc a b, ∀ y ∈ Icc (-r) r, levelPath o e n g x+y • n ∈ V
  joint : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc (-r) r)
  normal : ∀ x ∈ Icc a b, LineAmplitude (W x) r A B
  trace_smooth : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun u => W u 0) x
  trace_slope : ∀ x ∈ Icc a b, ‖deriv (fun u => W u 0) x‖≤C

def stripSlice (t r : ℝ) (F : Direction → ℝ) (o e n : Direction)
    (g : ℝ → ℝ) (W : ℝ → ℝ → ℂ) (x : ℝ) :=
  ∫ y in (-r)..r, carrier t (F (levelPath o e n g x+y • n))*W x y

def stripWave (t m r : ℝ) (F : Direction → ℝ) (o e n : Direction)
    (g : ℝ → ℝ) (W : ℝ → ℝ → ℂ) (x : ℝ) :=
  fresnel t m⁻¹ r*(osc t (graphPhase F o e n g 0) x*
    curvatureWeight m (graphCurv F o e n g) (fun u => W u 0) x)

variable {F : Direction → ℝ} {s t r A B C a b m : ℝ} {V : Set Direction}
  {o e n : Direction} {j : Bool} {g : ℝ → ℝ} {W : ℝ → ℝ → ℂ}

theorem strip_integrable (hab : a≤b) (hr : 0<r) (hs : 0<s) (h : OscPatch F s V e n j)
    (u : StripData F V o e n g a b r A B C W) (t : ℝ) :
    IntervalIntegrable (stripSlice t r F o e n g W) volume a b := by
  let P := fun z : Direction => levelPath o e n g z.1+z.2 • n
  have c : ContinuousOn (levelPath o e n g) (Icc a b) := fun x hx =>
    (graph_curvature hs h u.graph hx).1.continuousAt.continuousWithinAt
  have p : ContinuousOn P (Icc a b ×ˢ Icc (-r) r) :=
    (c.comp continuous_fst.continuousOn (fun _ hz => hz.1)).add
      (continuous_snd.continuousOn.smul continuousOn_const)
  have f : ContinuousOn F V := fun z hz => (h.jets z hz).smooth.continuousAt.continuousWithinAt
  have k : Continuous (carrier t) := by unfold carrier; fun_prop
  exact (closed_rectangle_fubini hab (by linarith : -r≤r)
    (w := fun x y => carrier t (F (P (x,y)))*W x y)
    ((k.comp_continuousOn (f.comp p (fun _ hz => u.inside _ hz.1 _ hz.2))).mul u.joint)).1

theorem strip_slice_error (ht : 0<t) (hr : 0<r) (hs : 0<s) (ha : 0≤A) (hb : 0≤B)
    (h : OscPatch F s V e n j) (u : StripData F V o e n g a b r A B C W)
    (hm : |m|=8*s) {x : ℝ} (hx : x ∈ Icc a b) (sign : 1≤m*graphCurv F o e n g x) :
    ‖stripSlice t r F o e n g W x-stripWave t m r F o e n g W x‖≤
      comparisonCost r (8*s) (2/s) A B*t^(-((2:ℝ)/3))+8*(8*s)/(t*r)*A := by
  let H := graphCurv F o e n g x
  let p := Real.sqrt (m*H)
  have hp : 1≤p := Real.one_le_sqrt.mpr sign
  have pos : 0<8*s := by positivity
  have ne : m≠0 := abs_pos.mp (hm.symm ▸ pos)
  have eq : m⁻¹*p^2=H := by
    rw [show p^2=m*H from Real.sq_sqrt (le_trans zero_le_one sign),inv_mul_cancel_left₀ ne]
  have hk : 1≤8*s*|m⁻¹| := by rw [abs_inv,←hm,mul_inv_cancel₀ (abs_ne_zero.mpr ne)]
  have q := common_quadratic ht pos hk hr hp eq
  obtain ⟨I,_,sub,_,_,zero⟩ := u.graph.domain
  have k := actual_normal_comparison ht hr.le hs ha hb h (u.inside x hx)
    (zero x (sub hx)) (u.normal x hx)
  let v := carrier t (F (levelPath o e n g x))*W x 0
  have size : ‖v‖≤A := by
    change ‖osc t (fun y => F (levelPath o e n g y)) x*W x 0‖≤_
    rw [norm_mul,osc_unit,one_mul]
    exact (u.normal x hx).size 0 ⟨by linarith,hr.le⟩
  have wave : stripWave t m r F o e n g W x=(p⁻¹ • fresnel t m⁻¹ r)*v := by
    simp only [stripWave,curvatureWeight,osc,graphPhase,zero_mul,sub_zero,p,H,v,carrier,
      Complex.real_smul]
    ring
  rw [wave]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fresnel t H r*v) _).trans
  refine add_le_add k ?_
  rw [←sub_mul,norm_mul]
  exact mul_le_mul q size (norm_nonneg _) (by positivity)

end Dispersion

end
end SlabHeat3D
