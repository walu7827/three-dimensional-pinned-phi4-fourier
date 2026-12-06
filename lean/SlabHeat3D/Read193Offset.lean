import SlabHeat3D.Read193Layout
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

open Fin.CommRing

/-- Identification on the physical board. The normal difference is
an equality of integers, while transverse differences are in ZMod M. -/
theorem offset193_at (u : RelativeStep) (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) (v : Fin d → J) (i j : I)
    (hn : (j.1.val:ℤ)-i.1.val=u.1) (hy : j.2.1-i.2.1=(u.2.1:ZMod M))
    (hz : j.2.2-i.2.2=(u.2.2:ZMod M)) :
    offset193 u B h e c x (v,i)=∑ b,
      ((readingRowAt B h (c 0) i (b 0)*readingRowAt B h (c 1) j (b 1):ℝ):ℂ)*
        x (putMarks e b v) := by
  have q : i+wrapStep n M u=j := by
    apply Prod.ext
    · change i.1+(u.1:Fin (n+1))=j.1
      rw [←hn,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Fin.cast_val_eq_self,
        Fin.cast_val_eq_self]
      abel
    exact Prod.ext (by change i.2.1+(u.2.1:ZMod M)=j.2.1; rw [←hy]; abel)
      (by change i.2.2+(u.2.2:ZMod M)=j.2.2; rw [←hz]; abel)
  unfold offset193
  dsimp only
  rw [q,if_pos hn]
  unfold read193 readWeight193
  apply sum_congr rfl
  intro b _
  rw [Fin.prod_univ_two]
  subst j
  rfl

/-- On the diagonal the shifted reading is exactly the R20 reading. -/
theorem offset193_zero (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) :
    offset193 (0,0,0) B h e c x=timedRead B h e c x := by
  funext z
  obtain ⟨v,i⟩ := z
  rw [offset193_at _ B h e c x v i i (by simp) (by simp) (by simp)]
  simp only [timedRead,readWeight,Fin.prod_univ_two]

end
end SlabHeat3D.EulerSum
