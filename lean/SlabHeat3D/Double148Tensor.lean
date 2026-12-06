import SlabHeat3D.Double148Rows
import SlabHeat3D.Double148Euler
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

local notation "Edge" => S → S → ℂ
local notation "Rows" => S → J → ℂ
local notation "Board" => Bool → S
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def free148 (P : Edge) (F : Fin 6 → Rows) (f : Board) : ComplexSlots J 6 :=
  fun u => P (f false) (f true)*∏ i,F i (f (place148 i)) (u i)

def sites148 (X : Type*) : (Bool → X) ≃ X × X where
  toFun f := (f false,f true)
  invFun q b := if b then q.2 else q.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv q := rfl

theorem free148_labels (V : Root) (A : Mat) (t : ℝ) :
    labelledSixth V A t=
      ∑ v,∑ f : Board,free148 (link148 V A t v) (legs148 V A t v) f := by
  rw [labelledSixth,sum_comm]
  conv_lhs =>
    arg 2
    ext l
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [←(sites148 S).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  funext u
  simp only [free148,Fin.prod_univ_succ,Fin.prod_univ_zero,Pi.smul_apply,smul_eq_mul,
    attachThree,attachLeg,slotTail,rowTensor,mul_one]
  rfl

def line148 (D : Mat) (F Y₀ : Rows) : Edge := fun i j => cPair D (F i) (Y₀ j)

def closed148 (σ : Equiv.Perm (Fin 6)) (D : Mat) (P : Edge) (F : Fin 6 → Rows) :=
  open148 (place148 ∘ σ) P (line148 D (F (σ 2)) (F (σ 3)))
    (line148 D (F (σ 4)) (F (σ 5))) (F (σ 0)) (F (σ 1))

theorem closed148_bound (σ : Equiv.Perm (Fin 6)) {A : Mat} {d t : ℝ}
    (k : 0≤d) (h : PairBound A d) (ht : 0≤t) (v : Fin 4) :
    size44 (closed148 σ (diff148 U G H) (link148 U A t v) (legs148 U A t v))≤
      (rowCost148 ν d)^7*(diffCost148 ν)^2*ε^4 := by
  have b : 0≤rowCost148 ν d := add_nonneg (by positivity) k
  have g : 0≤diffCost148 ν*ε^2 := by
    have c : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one zero_le_one)
    have q := gap_cost44_nonneg p
    unfold diffCost148
    positivity
  have f := legsFrame148 p a s k h ht v
  have w (i j) := framePair148 b g (f i) (f j) (diff148_frame p a s)
  exact (open148_bound _ (place148_count σ) b (mul_nonneg b (mul_nonneg g b))
    (linkFrame148 p a s k h ht v) (w (σ 2) (σ 3)) (w (σ 4) (σ 5)) (f (σ 0)) (f (σ 1))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
