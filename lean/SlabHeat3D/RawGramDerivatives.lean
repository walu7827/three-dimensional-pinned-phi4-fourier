import SlabHeat3D.CrossingDerivatives
import SlabHeat3D.RowVariations
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
local notation "W" => Set.Icc (0:ℝ) 1
local notation "G" => fun (a : α → J) (d : β → J) (t : ℝ) =>
  rawAppellGram (staticLaw ν g ε v t) a d

/-- R21 §2 step 3 on actual Gibbs entries. The identity from R15
is used only on the interval where the normalized laws are valid. -/
theorem raw_gram_differentiation (a : α → J) (d : β → J) :
    let f := fun b => rawCumulant ν g ε v b (Sum.elim a d)
    TwiceAlong (G a d)
      (fun t => ∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,firstProduct p.parts f t)
      (fun t => ∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,secondProduct p.parts f t) :=
  twice_along_congr
    (crossing_derivatives hν hg he hs (leftLabels α β) Finset.univ (Sum.elim a d))
    (fun _ ht => (raw_appell_expansion hν hg he hs ht a d).2)

theorem raw_gram_row_variations (a : α → J) :
    RowVariations ε (variationCost ν g (Fintype.card α+Fintype.card β)) (G a) := by
  let s := (Finset.univ : Finset (α ⊕ β))
  let A := leftLabels α β
  let z := fun d : β → J => Sum.elim a d
  let f := fun d b => rawCumulant ν g ε v b (z d)
  have fixed : ∀ i ∈ A,∃ x,∀ d,z d i=x := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact ⟨a k,fun _ => rfl⟩
  have sep : ∀ j k,(∀ i ∈ s,z j i=z k i) → j=k :=
    fun _ _ eq => funext fun l => eq (.inr l) (Finset.mem_univ _)
  have r : s.card=Fintype.card α+Fintype.card β := by simp [s]
  rw [←r]
  exact row_variations_of_formula (G a)
    (fun d t => ∑ p ∈ crossingPartitions A s,firstProduct p.parts (f d) t)
    (fun d t => ∑ p ∈ crossingPartitions A s,secondProduct p.parts (f d) t)
    (raw_gram_differentiation hν hg he hs a)
    (fun _ ht => crossing_derivative_sums hν hg he hs ht A s z fixed sep)

/-- Both orders may grow and both endpoints are included. -/
theorem raw_gram_variations :
    let C := variationCost ν g (Fintype.card α+Fintype.card β)
    (∀ a,RowVariations ε C (G a)) ∧ (∀ d,RowVariations ε C (fun a => G a d)) := by
  refine ⟨raw_gram_row_variations hν hg he hs,fun d => ?_⟩
  have e : (fun a => G a d)=(fun a t => rawAppellGram (staticLaw ν g ε v t) d a) := by
    funext a t
    exact raw_appell_symm _ _ _
  rw [e,Nat.add_comm (Fintype.card α) (Fintype.card β)]
  exact raw_gram_row_variations hν hg he hs d

end
end SlabHeat3D
