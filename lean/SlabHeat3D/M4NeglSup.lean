import SlabHeat3D.M4Asymp

/-!
# M4: negligibility uniformly over a finite range of levels

The error `η_*` of pr:dir-energy must bound the errors of every level `i\le m_*` and every insertion
count `l\le P` at once. Along a sequence of slabs the finite maximum is attained at some level, so it
is negligible as soon as the error is negligible along every sequence of levels (`negl_sup`). This is
how "uniform in `i\le m_*`" is read: each per-level bound (`negl_descE`, …) is stated along arbitrary
sequences `i_k`, `l_k` with `i_k\le m_*(n_k)`.
-/

namespace SlabHeat3D
open Filter Finset

variable {nS : ℕ → ℕ}

/-- **The finite maximum of errors that are negligible along every choice of index.** -/
theorem negl_sup {α : Type*} (F : ℕ → Finset α) (hne : ∀ j,(F j).Nonempty) (f : ℕ → α → ℝ)
    (h : ∀ σ : ℕ → α,(∀ j,σ j ∈ F j) → Negl nS (fun j => f j (σ j))) :
    Negl nS (fun j => (F j).sup' (hne j) (f j)) := by
  choose σ hσ hmax using fun j => exists_max_image (F j) (f j) (hne j)
  refine (h σ hσ).mono (Eventually.of_forall fun j => le_of_eq ?_)
  congr 1
  exact le_antisymm (sup'_le _ _ fun x hx => hmax j x hx) (le_sup' (f j) (hσ j))

/-- Every member is below the maximum. -/
theorem le_sup'_of {α : Type*} {F : Finset α} (hne : F.Nonempty) (f : α → ℝ) {x : α} (hx : x ∈ F) :
    f x ≤ F.sup' hne f := le_sup' f hx

end SlabHeat3D
