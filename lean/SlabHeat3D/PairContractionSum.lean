import SlabHeat3D.DiagramSummation
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

variable {V E S : Type*} [Fintype E] [Fintype S]
  (r : α → V) (a d : E → V) (T : E → S → S → ℂ) (R : α → S → S → ℂ)
  (P : PairBlock p → S × S → S → S → ℂ)

/-- A pair edge sums its two physical coordinates before taking
any norm. This retains cancellation for internal pairs as well. -/
def sumPairMatrix (b : PairBlock p) (i j : S) := ∑ y,P b y i j

def diagramProduct (Q : PairBlock p → S → S → ℂ)
    (u : DiagramVertex p V → S) (v : ∀ i : DiagramVertex p V,extraSite p i → S) :=
  ∏ e,diagramMatrix p T R Q e
    ((diagramLeg p r a e).elim (u (diagramStart p r a e)) (v (diagramStart p r a e)))
    (u (diagramEnd p r d e))

theorem sum_pair_product (u : DiagramVertex p V → S)
    (v : ∀ i : DiagramVertex p V,extraSite p i → S) :
    (∑ y : PairBlock p → S × S,diagramProduct p r a d T R (fun b => P b (y b)) u v)=
    diagramProduct p r a d T R (sumPairMatrix p P) u v := by
  let old := ∏ e,T e (u (.inl (a e))) (u (.inl (d e)))
  let rest := ∏ i : BlockLeg p,R i.2.val (u (.inl (r i.2.val)))
    (((numberLeg p i.1).symm i.2).elim (u (.inr i.1)) (v (.inr i.1)))
  have e (Q : PairBlock p → S → S → ℂ) :
      diagramProduct p r a d T R Q u v=old*((∏ b,Q b
        (u (.inl (r (firstPair p b)))) (u (.inl (r (lastPair p b)))))*rest) := by
    rw [diagramProduct,Fintype.prod_sum_type,Fintype.prod_sum_type]
    rfl
  simp_rw [e]
  rw [←mul_sum,←sum_mul]
  simp only [sumPairMatrix,Fintype.prod_sum]

variable [Fintype V] [DecidableEq V]

/-- Reassemble the original vertex sum and the occurrence sum into
the exact signed graph. The proof uses a bijection before contracting pairs. -/
theorem contract_pair_sites {n M : ℕ} [NeZero M]
    (T : E → Site n M → Site n M → ℂ) (R : α → Site n M → Site n M → ℂ)
    (P : PairBlock p → Site n M × Site n M → Site n M → Site n M → ℂ)
    (W : ∀ i : DiagramVertex p V,Site n M → (extraSite p i → Site n M) → ℂ)
    (F : (V → Site n M) → (α → Site n M) → ℂ)
    (h : ∀ f z,
      let y := groupSites p (Site n M) z
      let u := Sum.elim f y.2.1
      let v := extraAssignment (V:=V) p (Site n M) y.2.2
      F f z=(∏ i,W i (u i) (v i))*diagramProduct p r a d T R (fun b => P b (y.1 b)) u v) :
    (∑ f,∑ z,F f z)=blockGraph (diagramStart p r a) (diagramEnd p r d)
      (diagramLeg p r a) (diagramMatrix p T R (sumPairMatrix p P)) W := by
  rw [sum_diagram_sites p F (fun u v y => (∏ i,W i (u i) (v i))*
    diagramProduct p r a d T R (fun b => P b (y b)) u v) h]
  simp_rw [←mul_sum,sum_pair_product]
  rfl

end
end SlabHeat3D.EulerSum
