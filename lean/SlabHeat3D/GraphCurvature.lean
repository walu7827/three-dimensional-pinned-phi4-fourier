import SlabHeat3D.PatchStationary
import SlabHeat3D.CommonQuadratic
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def graphCurv (F : Direction → ℝ) (o e n : Direction) (g : ℝ → ℝ) (x : ℝ) :=
  hess F (levelPath o e n g x) n n

theorem mixed_normal_bound {F : Direction → ℝ} {s p : ℝ} {y e n : Direction}
    (hs : 0<s) (h : JetComparison F s y 1) (a : axesPair e n) (hp : |p|≤24) :
    |tensor3 F y (e+p • n) n n|≤26/s := by
  obtain ⟨hn,hd⟩ := shear_size a hp
  have m : |cubicForm (e+p • n) n|≤24 := by
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cubicForm,ex,ey,hp]
  have v := h.cubic _ _ hd hn
  have u := abs_sub_abs_le_abs_sub (s*tensor3 F y (e+p • n) n n) (cubicForm (e+p • n) n)
  rw [abs_mul,abs_of_pos hs] at u
  rw [le_div_iff₀ hs]
  linarith only [u,v,m]

theorem graph_curvature {F : Direction → ℝ} {V : Set Direction} {s L a b : ℝ}
    {o e n : Direction} {j : Bool} {g : ℝ → ℝ} (hs : 0<s) (h : OscPatch F s V e n j)
    (seg : LevelSegment F V o e n g L a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ContDiffAt ℝ ⊤ (levelPath o e n g) x ∧ |deriv g x|≤24 ∧
    ContDiffAt ℝ ⊤ (graphCurv F o e n g) x ∧
    1≤8*s*|graphCurv F o e n g x| ∧ |deriv (graphCurv F o e n g) x|≤26/s := by
  obtain ⟨I,hi,sub,sm,inside,level⟩ := seg.domain
  let P := levelPath o e n g
  let d := e+deriv g x • n
  have k := sm x (sub hx)
  have p : ContDiffAt ℝ ⊤ P x :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add (k.smul contDiffAt_const)
  have dp : HasDerivAt P d x := by
    simpa only [P,d,levelPath,one_smul] using ((((hasDerivAt_id' x).smul_const e).const_add o).add
      ((k.differentiableAt (by simp)).hasDerivAt.smul_const n))
  have a := h.normal _ (inside x (sub hx))
  have jets := h.jets _ (inside x (sub hx))
  have f : ContDiffAt ℝ ⊤ F (P x) := jets.smooth
  have eq : (fun t => dir F n (P t)) =ᶠ[𝓝 x] fun _ => L := by
    filter_upwards [hi.mem_nhds (sub hx)] with t ht
    exact level t ht
  have z : hess F (P x) d n=0 :=
    ((along_gradient (g := P) (d := fun _ => d) f dp n).congr_of_eventuallyEq eq.symm).unique
      (hasDerivAt_const _ _)
  have slope : deriv g x= -(hess F (P x) e n)/hess F (P x) n n := by
    rw [eq_div_iff (normal_nonzero a)]
    unfold d at z
    rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at z
    linarith only [z]
  have size : |deriv g x|≤24 := slope.symm ▸ normal_slope a hs
  have H : ContDiffAt ℝ ⊤ (hess F) (P x) :=
    (f.fderiv_right (m := ⊤) le_top).fderiv_right le_top
  have q := ((((H.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x dp).clm_apply
    (hasDerivAt_const x n)).clm_apply (hasDerivAt_const x n)).deriv
  simp only [Function.comp_apply,map_zero,
    add_zero] at q
  refine ⟨p,size,((H.comp x p).clm_apply contDiffAt_const).clm_apply contDiffAt_const,?_,?_⟩
  · have l := a.lower
    rw [abs_mul,abs_of_pos hs] at l
    unfold graphCurv
    linarith only [l]
  · have v : deriv (graphCurv F o e n g) x=tensor3 F (P x) d n n := q
    rw [v]
    exact mixed_normal_bound hs jets a.axes size

end Dispersion

end
end SlabHeat3D
