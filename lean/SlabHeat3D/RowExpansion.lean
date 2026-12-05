import SlabHeat3D.RowTranslation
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

/-- The same finite list represents the exact matrix and its frozen
symbol. Terms with coincident displacements remain in the sum. -/
def HasRows (A : ∀ n,S n → S n → ℂ) (f : PacketPoint → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → RowTerm),
    (∀ n a b,A n a b=∑ i,rowEntry (T i) a b) ∧
    ∀ x,f x=∑ i,rowSymbol (T i) x

variable {A D : ∀ n,Site n (m n) → Site n (m n) → ℂ} {f g : PacketPoint → ℂ}

theorem rows_single (t : RowTerm) :
    HasRows (m:=m) (fun _ => rowEntry t) (rowSymbol t) :=
  ⟨Unit,inferInstance,fun _ => t,by simp,by simp⟩

theorem rows_zero : HasRows (m:=m) (fun _ _ _ => 0) (fun _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,by simp,by simp⟩

theorem rows_sum {ι : Type} [Fintype ι] {a : ι → ∀ n,S n → S n → ℂ}
    {p : ι → PacketPoint → ℂ} (h : ∀ i,HasRows (a i) (p i)) :
    HasRows (fun n x y => ∑ i,a i n x y) (fun z => ∑ i,p i z) := by
  choose κ k T b c using h
  letI := k
  refine ⟨Sigma κ,inferInstance,fun i => T i.1 i.2,?_,?_⟩
  · intro n x y
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => b i n x y
  · intro z
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => c i z

theorem rows_compose (a : HasRows A f) (b : HasRows D g) :
    HasRows (fun n x y => ∑ z,A n x z*D n z y) (fun x => f x*g x) := by
  unfold HasRows at a
  rcases a with ⟨ι,fi,T,h,k⟩
  unfold HasRows at b
  rcases b with ⟨κ,fk,U,r,s⟩
  letI := fi
  letI := fk
  refine ⟨ι × κ,inferInstance,fun i => composeRow (T i.1) (U i.2),?_,?_⟩
  · intro n x y
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [h,r,sum_mul_sum,compose_row_entry]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  · intro x
    simp only [k,s,sum_mul_sum,Fintype.sum_prod_type,compose_row_symbol]

theorem rows_transpose (a : HasRows A f) :
    HasRows (fun n x y => A n y x) (fun x => f (reverseWave x)) := by
  unfold HasRows at a
  rcases a with ⟨ι,fi,T,h,k⟩
  letI := fi
  refine ⟨ι,fi,fun i => transposeRow (T i),?_,?_⟩
  · simpa only [transpose_row_entry] using (fun n x y => h n y x)
  · simpa only [transpose_row_symbol] using (fun x => k (reverseWave x))

theorem rows_scale (a : HasRows A f) (c : ℂ) :
    HasRows (fun n x y => A n x y*c) (fun x => f x*c) := by
  unfold HasRows at a
  rcases a with ⟨ι,fi,T,h,k⟩
  letI := fi
  let U := fun i => (⟨(T i).step,(T i).freq,(fun n => (T i).weight n*c),
    (T i).limit*c,(T i).tends.mul_const c⟩ : RowTerm)
  refine ⟨ι,fi,U,?_,?_⟩
  · intro n x y
    change A n x y*c=_
    rw [h,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [U,rowEntry,ite_mul,zero_mul]
    split <;> ring
  · intro x
    change f x*c=_
    rw [k,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [U,rowSymbol,rowValue]
    ring

end
end SlabHeat3D
