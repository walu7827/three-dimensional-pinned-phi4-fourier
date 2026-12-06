import SlabHeat3D.Read192Replace
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S

variable {d : ℕ}

/-- In the preceding tensor the first slot supplied the momentum at birth.
The surviving marked slot is q in its ordered tail. -/
def preceding192 (q : Fin (d+1)) : MarkLayout (d+2) d :=
  let g : Fin 2 ⊕ Fin d → Fin (d+2) :=
    Sum.elim ![0,q.succ] (fun j => (q.succAbove j).succ)
  Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨.inl 0,rfl⟩
    | succ j =>
      by_cases h : j=q
      · subst j; exact ⟨.inl 1,rfl⟩
      obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq h
      exact ⟨.inr u,rfl⟩,by simp; omega⟩)

theorem put_preceding192 {Y : Type} (q : Fin (d+1)) (x y : Y) (w : Fin d → Y) :
    putMarks (preceding192 q) ![x,y] w=slotCons x (placeAt q y w) := by
  funext i
  obtain ⟨u,rfl⟩ := (preceding192 q).surjective i
  simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply]
  cases u with
  | inl i =>
    fin_cases i
    · rfl
    · exact (place_same q y w).symm
  | inr i => exact (place_other q y w i).symm

theorem preceding_read192 (B : Mat) (u v : Equiv.Perm S) (b : Bool) (q : Fin (d+1))
    (X : ComplexSlots J (d+2)) (j : S) (w : Fin d → J) :
    read193 ![u,v] B 0 (preceding192 q) ![true,b] X (w,j)=
      ∑ y,(readingRowAt B 0 b (v j) y:ℂ)*complexMomentumSlice X (u j) (placeAt q y w) := by
  rw [read193,sum_two_coordinates]
  simp only [readWeight193,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    put_preceding192,Complex.ofReal_mul,complexMomentumSlice]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  have e (x : J) : readingRowAt B 0 true (u j) x=if .inr (u j)=x then 1 else 0 := by
    rw [reading_row_zero]
    cases x <;> simp [siteReadingRow,chartEntry]
  simp [e,apply_ite Complex.ofReal,ite_mul]

end
end SlabHeat3D.EulerSum
