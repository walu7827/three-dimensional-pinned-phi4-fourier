import SlabHeat3D.FreshMass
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


theorem sum_mark_at {X Y : Type*} [Fintype X] [AddCommMonoid Y] (r : Fin 2)
    (f : (Fin 2 → X) → Y) :
    (∑ b,f b)=∑ x,∑ y,f (placeAt r x (fun _ => y)) := by
  let p : (Fin 1 → X) ≃ X :=
    ⟨fun b => b 0,fun y _ => y,fun b => funext fun j => by rw [Subsingleton.elim j 0],fun _ => rfl⟩
  rw [sum_place r]
  exact sum_congr rfl fun x _ => (p.symm.sum_comp (fun b => f (placeAt r x b))).symm

theorem weight_mark_at (B : Mat) (h : ℝ) (j : I) (c : Fin 2 → Bool) (r : Fin 2) (x y : J) :
    readWeight B h c j (placeAt r x (fun _ => y))=
      readingRowAt B h (c r) j x*readingRowAt B h (c (r.succAbove 0)) j y := by
  rw [readWeight,Fin.prod_univ_succAbove _ r,place_same,Fintype.prod_unique]
  rw [place_other]
  rfl

theorem fresh_read_term (B : Mat) (t h : ℝ) (i j : I) (T : ComplexSlots J k)
    {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)} {a : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (c : Fin 2 → Bool) (z : J) (w : Fin k → J) :
    timedRead B h e c (attachThree (initialReading B t i) T) (placeAt s z w,j)=
      (initialReading B t i z:ℂ)*((newLegEntry B (t+h) (c r) i j:ℂ)*
        ∑ y,(readingRowAt B h (c (r.succAbove 0)) j y:ℂ)*
          attachLeg (initialReading B t i) T (otherLabels e r s a (y,w))) := by
  rw [timedRead,sum_mark_at r,←new_leg_shift,dotProduct,Complex.ofReal_sum,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [weight_mark_at]
  change _*attachThree _ T (freshLabels e r s x y z w)=_
  rw [fresh_split hm hf ha am af]
  simp only [Complex.ofReal_mul]
  ring

end
end SlabHeat3D
