import SlabHeat3D.RemainingLabels
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


def otherLabels (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (s : Fin (k+1))
    (a : Fin (k+3)) (p : J × (Fin k → J)) :=
  remainingSlots a (freshLabels e r s p.1 p.1 p.1 p.2)

theorem marked_ne_free (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (s : Fin (k+1)) :
    e (.inl r)≠e (.inr s) := e.injective.ne Sum.inl_ne_inr

variable {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)} {a : Fin (k+3)}

omit [NeZero M] in
theorem other_labels_eq (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (x y z : J) (w : Fin k → J) :
    remainingSlots a (freshLabels e r s x y z w)=otherLabels e r s a (y,w) := by
  apply (remaining_eq_iff hm hf ha (marked_ne_free e r s) am af _ _).mpr
  intro i im iff'
  obtain ⟨q,rfl⟩ := e.surjective i
  cases q with
  | inl q =>
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show q≠r from fun h => im (by rw [h]))
    simp only [fresh_mark_label,place_other]
  | inr q =>
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show q≠s from fun h => iff' (by rw [h]))
    simp only [fresh_free_label,place_other]

omit [NeZero M] in
theorem other_labels_injective (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s)) :
    Function.Injective (otherLabels (n:=n) (M:=M) e r s a) := by
  intro v w eq
  have h := (remaining_eq_iff hm hf ha (marked_ne_free e r s) am af _ _).mp eq
  apply Prod.ext
  · have q := h (e (.inl (r.succAbove 0)))
      (e.injective.ne (Sum.inl_injective.ne (r.succAbove_ne 0))) (marked_ne_free _ _ _)
    simpa only [fresh_mark_label,place_other] using q
  · funext j
    have q := h (e (.inr (s.succAbove j))) (marked_ne_free _ _ _).symm
      (e.injective.ne (Sum.inr_injective.ne (s.succAbove_ne j)))
    simpa only [fresh_free_label,place_other] using q

omit [NeZero M] in
theorem fresh_split (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (b : J → ℝ) (T : ComplexSlots J k) (x y z : J) (w : Fin k → J) :
    attachThree b T (freshLabels e r s x y z w)=
      (b x:ℂ)*b z*attachLeg b T (otherLabels e r s a (y,w)) := by
  rw [split_new_positions hm hf ha (marked_ne_free e r s) am af,
    fresh_mark_label,fresh_free_label,place_same,place_same,other_labels_eq hm hf ha am af]

end
end SlabHeat3D
