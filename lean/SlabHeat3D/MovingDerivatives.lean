import SlabHeat3D.PhysicalFlight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate only in the frequency variable. Smooth dependence on
the parameters gives a single bound on the whole compact parameter set. -/
theorem frequency_derivative_smooth {f : E → ℝ → F} {p : E} {u : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (p,u)) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun x : E × ℝ => iteratedDeriv m (f x.1) x.2) (p,u) := by
  induction m generalizing p u with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ m ih =>
    have a : ContDiffAt ℝ ∞
        (Function.uncurry (fun x : E × ℝ => iteratedDeriv m (f x.1))) ((p,u),u) :=
      (ih h).comp (f:=fun x : (E × ℝ) × ℝ => (x.1.1,x.2)) ((p,u),u)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have b := a.fderiv (contDiffAt_snd (n:=∞)) (by simp)
    simp only [iteratedDeriv_succ]
    exact b.clm_apply (contDiffAt_const (c:=(1:ℝ)))

theorem frequency_derivative_bound {f : E → ℝ → F} {s : Set E} {t : Set ℝ}
    (hs : IsCompact s) (ht : IsCompact t)
    (h : ∀ p ∈ s,∀ u ∈ t,ContDiffAt ℝ ∞ (Function.uncurry f) (p,u)) (m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p ∈ s,∀ u ∈ t,‖iteratedDeriv m (f p) u‖≤C := by
  have a : ContinuousOn (fun x : E × ℝ => iteratedDeriv m (f x.1) x.2) (s ×ˢ t) :=
    fun x hx => (frequency_derivative_smooth (h x.1 hx.1 x.2 hx.2) m).continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := (hs.prod ht).exists_bound_of_continuousOn a
  exact ⟨max C 0,le_max_right _ _,fun p hp u hu =>
    (b (p,u) ⟨hp,hu⟩).trans (le_max_left _ _)⟩

theorem frequency_derivative_support (f : ℝ → ℂ) (m : ℕ) :
    tsupport (iteratedDeriv m f) ⊆ tsupport f := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

end
end SlabHeat3D
