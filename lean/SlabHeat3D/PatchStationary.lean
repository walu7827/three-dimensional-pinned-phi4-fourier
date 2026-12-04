import SlabHeat3D.StationaryComparison
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

theorem normal_ray_third {F : Direction → ℝ} {o n : Direction} {y : ℝ}
    (h : ContDiffAt ℝ ⊤ F (o+y • n)) :
    deriv (deriv (deriv (normalRay F o n))) y=tensor3 F (o+y • n) n n n := by
  let P := fun x : ℝ => o+x • n
  have d : HasDerivAt P n y := by
    simpa only [P,one_smul] using (((hasDerivAt_id' y).smul_const n).const_add o)
  have eq : deriv (deriv (normalRay F o n)) =ᶠ[𝓝 y] fun x => hess F (P x) n n := by
    filter_upwards [d.continuousAt.tendsto.eventually (h.eventually (by simp))] with x hx
    exact (normal_ray_jet hx).2.2
  have k := along_quadratic (g := P) (t := y) (d := fun _ => n) h d (hasDerivAt_const y n)
  simpa only [map_zero,mul_zero,add_zero,P] using eq.deriv.eq_of_nhds.trans k.deriv

theorem normal_third_bound {F : Direction → ℝ} {s : ℝ} {y e n : Direction} (hs : 0<s)
    (h : JetComparison F s y 1) (p : axesPair e n) :
    |tensor3 F y n n n|≤2/s := by
  have k : ‖n‖≤25 ∧ |cubicForm n n|≤1 := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [cubicForm,ex,ey,Prod.norm_def]
  have v := h.cubic n n k.1 k.1
  have u := abs_sub_abs_le_abs_sub (s*tensor3 F y n n n) (cubicForm n n)
  rw [abs_mul,abs_of_pos hs] at u
  rw [le_div_iff₀ hs]
  linarith only [u,v,k.2]

structure OscPatch (F : Direction → ℝ) (s : ℝ) (V : Set Direction)
    (e n : Direction) (j : Bool) : Prop extends PatchType F s V e n j where
  jets : ∀ y ∈ V, JetComparison F s y 1

variable {F : Direction → ℝ} {s t r A B : ℝ} {V : Set Direction} {o e n : Direction} {j : Bool}

theorem patch_stationary_line (hr : 0≤r) (hs : 0<s) (h : OscPatch F s V e n j)
    (inside : ∀ x ∈ Icc (-r) r, o+x • n ∈ V) (zero : dir F n o=0) :
    StationaryLine (normalRay F o n) r (8*s) (2/s) := by
  have sm (x) (hx : x ∈ Icc (-r) r) := (h.jets _ (inside x hx)).smooth
  have z := (normal_ray_jet (sm 0 ⟨neg_nonpos.mpr hr,hr⟩)).2.1
  refine ⟨fun x hx => (normal_ray_jet (sm x hx)).1,by simpa [zero] using z,?_,?_⟩
  · intro x hx
    have l := (h.normal _ (inside x hx)).lower
    rw [abs_mul,abs_of_pos hs] at l
    rw [(normal_ray_jet (sm x hx)).2.2]
    linarith only [l]
  · intro x hx
    rw [normal_ray_third (sm x hx)]
    exact normal_third_bound hs (h.jets _ (inside x hx)) (h.normal _ (inside x hx)).axes


theorem actual_normal_comparison (ht : 0<t) (hr : 0≤r) (hs : 0<s) (ha : 0≤A) (hb : 0≤B)
    (h : OscPatch F s V e n j) (inside : ∀ x ∈ Icc (-r) r, o+x • n ∈ V)
    (zero : dir F n o=0) {w : ℝ → ℂ} (amp : LineAmplitude w r A B) :
    ‖(∫ x in (-r)..r, carrier t (F (o+x • n))*w x)-
      (∫ x in (-r)..r, osc t (parabola (hess F o n n)) x)*(carrier t (F o)*w 0)‖≤
      comparisonCost r (8*s) (2/s) A B*t^(-((2:ℝ)/3)) := by
  have q := stationary_comparison ht hr (by positivity) (by positivity) ha hb
    (patch_stationary_line hr hs h inside zero) amp
  have k := (normal_ray_jet (h.jets _ (inside 0 ⟨neg_nonpos.mpr hr,hr⟩)).smooth).2.2
  rw [k] at q
  simpa only [osc,normalRay,carrier,zero_smul,add_zero] using q

end Dispersion

end
end SlabHeat3D
