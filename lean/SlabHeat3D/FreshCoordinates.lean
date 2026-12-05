import SlabHeat3D.NewLegCovariance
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


/-- The three positions at the front are precisely the newborn legs. -/
def touchesNew (e : MarkLayout (k+3) (k+1)) : Prop :=
  ∃ r : Fin 2,(e (.inl r)).val<3

theorem free_new_coordinate (e : MarkLayout (k+3) (k+1)) :
    ∃ s : Fin (k+1),(e (.inr s)).val<3 := by
  by_contra! h
  let f := fun a : Fin 3 => (⟨a.val,by omega⟩ : Fin (k+3))
  have p (a : Fin 3) : ∃ r : Fin 2,e (.inl r)=f a := by
    obtain ⟨x,hx⟩ := e.surjective (f a)
    cases x with
    | inl r => exact ⟨r,hx⟩
    | inr s =>
      have z := h s
      rw [hx] at z
      exact False.elim (not_le.mpr a.isLt z)
  choose g hg' using p
  have inj : Function.Injective g := by
    intro a b eq
    have t : f a=f b := by rw [←hg',←hg',eq]
    exact Fin.ext (congrArg (fun x : Fin (k+3) => x.val) t)
  have z := Fintype.card_le_of_injective g inj
  simp at z

theorem remaining_new_coordinate {m f : Fin (k+3)} (hm : m.val<3) (hf : f.val<3) (ne : m≠f) :
    ∃ a : Fin (k+3),a.val<3 ∧ a≠m ∧ a≠f := by
  let a : Fin (k+3) := ⟨3-m.val-f.val,by omega⟩
  have h : a.val=3-m.val-f.val := rfl
  exact ⟨a,by omega,by omega,by omega⟩

def remainingSlots (a : Fin (k+3)) (v : Fin (k+3) → J) :=
  slotCons (v a) (slotTail (slotTail (slotTail v)))

omit [NeZero M] in
theorem split_new_positions {m f a : Fin (k+3)} (hm : m.val<3) (hf : f.val<3) (ha : a.val<3)
    (ne : m≠f) (am : a≠m) (af : a≠f) (b : J → ℝ) (T : ComplexSlots J k)
    (v : Fin (k+3) → J) :
    attachThree b T v=(b (v m):ℂ)*b (v f)*attachLeg b T (remainingSlots a v) := by
  let x : Fin (k+3) := 0
  let y : Fin (k+3) := (0 : Fin (k+2)).succ
  let z : Fin (k+3) := (0 : Fin (k+1)).succ.succ
  have h : (m=x ∧ f=y ∧ a=z) ∨ (m=x ∧ f=z ∧ a=y) ∨
      (m=y ∧ f=x ∧ a=z) ∨ (m=y ∧ f=z ∧ a=x) ∨
      (m=z ∧ f=x ∧ a=y) ∨ (m=z ∧ f=y ∧ a=x) := by
    have hx : x.val=0 := rfl
    have hy : y.val=1 := rfl
    have hz : z.val=2 := rfl
    omega
  simp only [remainingSlots,attachThree,attachLeg,slot_head_cons,slot_tail_cons]
  change (b (v x):ℂ)*(b (v y)*(b (v z)*_))=_
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

end
end SlabHeat3D
