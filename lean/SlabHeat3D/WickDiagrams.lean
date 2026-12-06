import SlabHeat3D.SitePartitionGraph
import SlabHeat3D.TensorPartitions
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {α β V E W D : Type*}

/-- R14 §1 input. The open leg i is attached at r i. Its physical
row has a position column and a momentum column at every site. -/
structure WickDiagram (n M : ℕ) [NeZero M] (α V E : Type*) where
  a : E → V
  d : E → V
  r : α → V
  weight : V → Site n M → ℂ
  matrix : E → Site n M → Site n M → ℂ
  row : α → Site n M → SlabCoord (Site n M) → ℂ

variable (X : WickDiagram n M α V E) (Y : WickDiagram n M β W D)

def WickDiagram.column (c : α → Bool) (i : α) (x y : S) :=
  X.row i x (if c i then Sum.inr y else Sum.inl y)

/-- Conjugate the left input and keep the two sets of summation
vertices disjoint, even for the variance of one test. -/
def WickDiagram.paired : WickDiagram n M (α ⊕ β) (V ⊕ W) (E ⊕ D) where
  a := Sum.map X.a Y.a
  d := Sum.map X.d Y.d
  r := Sum.map X.r Y.r
  weight := Sum.elim (fun v x => conj (X.weight v x)) Y.weight
  matrix := Sum.elim (fun e x y => conj (X.matrix e x y)) Y.matrix
  row := Sum.elim (fun i x j => conj (X.row i x j)) Y.row

variable [Fintype α] [Fintype β] [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype D]

def WickDiagram.tensor (j : α → J) :=
  ∑ f : V → S,((∏ v,X.weight v (f v))*(∏ e,X.matrix e (f (X.a e)) (f (X.d e))))*
    ∏ i,X.row i (f (X.r i)) (j i)

def WickDiagram.admissible : Prop :=
  Connected X.a X.d ∧ ∀ v,Even (degree X.a X.d univ v+∑ i,if X.r i=v then 1 else 0)

theorem paired_tensor (j : α → J) (k : β → J) :
    conj (X.tensor j)*Y.tensor k=(X.paired Y).tensor (Sum.elim j k) := by
  unfold WickDiagram.tensor
  rw [map_sum,sum_mul,←(Equiv.sumArrowEquivProdArrow V W S).symm.sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  simp only [map_mul,map_prod,Fintype.prod_sum_type]
  have e : (Equiv.sumArrowEquivProdArrow V W S).symm (f,g)=Sum.elim f g := rfl
  simp only [WickDiagram.paired,e,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr]
  ring

variable [DecidableEq α]

theorem tensor_site_sum (μ H : Measure (Phase n M)) (A : Finset α)
    (p : Finpartition (univ : Finset α)) :
    (∑ j : α → J,X.tensor j*∏ b ∈ p.parts,
      (wickBlock μ H (fun i x => energyChart 1 x (j i)) A b:ℂ))=
    ∑ c,sitePartition p μ H A c X.r X.a X.d X.weight X.matrix (X.column c) := by
  rw [←(componentAssignments (n:=n) (M:=M) α).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  simp only [WickDiagram.tensor,sum_mul,sitePartition]
  rw [sum_comm]
  rfl

end
end SlabHeat3D.EulerSum
