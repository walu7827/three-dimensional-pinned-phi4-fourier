import SlabHeat3D.RowExpansion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ


def HasBlocks (A : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ) (f : Sym) : Prop :=
  ∀ i j,HasRows (m:=m) (fun n x y => A n (energyIndex i x) (energyIndex j y))
    (fun z => f z i j)

variable {A B : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ} {f g : Sym}

theorem blocks_mul (a : HasBlocks A f) (b : HasBlocks B g) :
    HasBlocks (fun n => A n*B n) (fun x => f x*g x) := by
  intro i j
  have h := rows_sum (fun k => rows_compose (a i k) (b k j))
  simp only [Matrix.mul_apply]
  have e (n) (v : E n → ℂ) : (∑ z,v z)=∑ k,∑ x,v (energyIndex k x) := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm]
    rfl
  simp_rw [e]
  exact h

theorem blocks_transpose (a : HasBlocks A f) :
    HasBlocks (fun n => (A n)ᵀ) (fun x => (f (reverseWave x))ᵀ) :=
  fun i j => rows_transpose (a j i)

def turnSymbol (F : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  fun i j => F i j*(if j then -1 else 1)

theorem blocks_reverse (a : HasBlocks A f) :
    HasBlocks (fun n => reverseColumns (A n)) (fun x => turnSymbol (f x)) := by
  intro i j
  have h := rows_scale (a i j) (if j then -1 else 1)
  cases j <;> simpa only [reverseColumns,energyIndex,momentumSign,turnSymbol,
    Bool.false_eq_true,if_false,if_true,Sum.elim_inl,Sum.elim_inr,
    Complex.ofReal_neg,Complex.ofReal_one] using h

theorem blocks_identity : HasBlocks (m:=m) (fun _ => 1) (fun _ => 1) := by
  intro i j
  by_cases h : i=j
  · subst j
    let t : RowTerm := ⟨0,0,fun _ => 1,1,tendsto_const_nhds⟩
    have a := rows_single (m:=m) t
    have e (n) : (rowEntry t : Site n (m n) → Site n (m n) → ℂ)=
        fun x y => if x=y then 1 else 0 := by
      funext x y
      have z : wrapStep n (m n) 0=0 := by simp [wrapStep]
      simp [rowEntry,t,z,eq_comm]
    have v : rowSymbol t=fun _ => 1 := by
      funext x
      simp [rowSymbol,rowValue,stepWave,t]
    simp_rw [e,v] at a
    cases i <;> simpa [Matrix.one_apply,energyIndex] using a
  · cases i <;> cases j <;> first | contradiction | simpa [Matrix.one_apply,energyIndex] using
      (rows_zero (m:=m))

theorem blocks_choice (a : HasBlocks A f) (s : Bool) :
    HasBlocks (fun n => if s then A n else 1) (fun x => if s then f x else 1) := by
  cases s
  · exact blocks_identity
  · exact a

end
end SlabHeat3D
