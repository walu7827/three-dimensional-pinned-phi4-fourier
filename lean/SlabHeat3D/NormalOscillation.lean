import SlabHeat3D.OscillationScale
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def normalRay (F : Direction → ℝ) (o n : Direction) (y : ℝ) := F (o+y • n)

theorem normal_ray_jet {F : Direction → ℝ} {o n : Direction} {y : ℝ}
    (h : ContDiffAt ℝ ⊤ F (o+y • n)) :
    ContDiffAt ℝ ⊤ (normalRay F o n) y ∧
    deriv (normalRay F o n) y=dir F n (o+y • n) ∧
    deriv (deriv (normalRay F o n)) y=hess F (o+y • n) n n := by
  let P := fun x : ℝ => o+x • n
  have d (x) : HasDerivAt P n x := by
    simpa only [P,one_smul] using (((hasDerivAt_id' x).smul_const n).const_add o)
  have p : ContDiff ℝ ⊤ P := by unfold P; fun_prop
  have eq : deriv (normalRay F o n) =ᶠ[𝓝 y] fun x => dir F n (P x) := by
    filter_upwards [(d y).continuousAt.tendsto.eventually (h.eventually (by simp))] with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (d x)).deriv
  refine ⟨h.comp y p.contDiffAt,eq.eq_of_nhds,eq.deriv.eq_of_nhds.trans ?_⟩
  exact (((dir_smooth h n).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    (d y)).deriv.trans (dir_second h n n)

variable {F : Direction → ℝ} {V : Set Direction} {s t a b : ℝ} {o e n : Direction} {j : Bool}

theorem normal_primitive (hs : 0<s) (ht : 0<t) (h : PatchType F s V e n j)
    (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z) (inside : ∀ x ∈ Icc a b, o+x • n ∈ V) :
    PrimitiveBound a b t (oscRate 2 (8*s) t) (normalRay F o n) := by
  apply scaled_primitive le_rfl (by positivity) ht
  · exact fun x hx => (normal_ray_jet (sm _ (inside x hx))).1
  intro x hx
  have q := (h.normal _ (inside x hx)).lower
  rw [abs_mul,abs_of_pos hs] at q
  change 1≤8*s*|deriv (deriv (normalRay F o n)) x|
  rw [(normal_ray_jet (sm _ (inside x hx))).2.2]
  linarith only [q]

theorem normal_oscillation (hab : a≤b) (hs : 0<s) (ht : 0<t) (h : PatchType F s V e n j)
    (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z) (inside : ∀ x ∈ Icc a b, o+x • n ∈ V)
    {w : ℝ → ℂ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, carrier t (F (o+x • n))*w x‖≤oscRate 2 (8*s) t*lineBudget a b w := by
  have k := normal_primitive hs ht h sm inside
  exact weight_primitive hab k.1 hw k.2

theorem normal_nonstationary (hab : a≤b) (ht : 0<t) (h : PatchType F s V e n j)
    (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z) (inside : ∀ x ∈ Icc a b, o+x • n ∈ V)
    {δ : ℝ} (hδ : 0<δ) (away : ∀ x ∈ Icc a b, δ≤|dir F n (o+x • n)|)
    {w : ℝ → ℂ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, carrier t (F (o+x • n))*w x‖≤4*(t*δ)⁻¹*lineBudget a b w := by
  apply weighted_first (f := normalRay F o n) hab ht
    (fun x hx => (normal_ray_jet (sm _ (inside x hx))).1) _ _ hw
  · intro x hx
    rw [(normal_ray_jet (sm _ (inside x hx))).2.1]
    apply le_trans _ (mul_le_mul_of_nonneg_left (away x hx) (by positivity : 0≤t*(t*δ)⁻¹))
    exact le_of_eq (by field_simp)
  · intro x hx
    rw [(normal_ray_jet (sm _ (inside x hx))).2.2]
    exact normal_nonzero (h.normal _ (inside x hx))

end Dispersion

end
end SlabHeat3D
