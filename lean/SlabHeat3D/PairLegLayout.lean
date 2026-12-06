import SlabHeat3D.SplitCrossingVertex
import SlabHeat3D.EnergySlice
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {k : ℕ} {X : Type*}

abbrev LegPair (k : ℕ) := ↥(powersetCard 2 (univ : Finset (Fin k)))

theorem leg_pair_card (s : LegPair k) : s.val.card=2 :=
  (mem_powersetCard.mp s.property).2

theorem remaining_card (s : LegPair k) : s.valᶜ.card=k-2 := by
  rw [card_compl,Fintype.card_fin,leg_pair_card]

/-- Two chosen labels in increasing order, then their complement in
increasing order. This just permutes the original k labels. -/
def pairLayout (s : LegPair k) : Fin 2 ⊕ Fin (k-2) ≃ Fin k :=
  let l := (s.val.orderIsoOfFin (leg_pair_card s)).toEquiv
  let r := (s.valᶜ.orderIsoOfFin (remaining_card s)).toEquiv
  let e : ↥(s.valᶜ) ≃ {i // i ∉ s.val} := Equiv.subtypeEquivRight (fun _ => mem_compl)
  (l.sumCongr (r.trans e)).trans (Equiv.sumCompl (· ∈ s.val))

def restLegs (s : LegPair k) : Fin (k-2) ↪ Fin k :=
  (s.valᶜ.orderEmbOfFin (remaining_card s)).toEmbedding

theorem rest_legs_map (s : LegPair k) : univ.map (restLegs s)=s.valᶜ :=
  map_orderEmbOfFin_univ _ _

def fillLegs (s : LegPair k) (b : Fin 2 → X) (d : Fin (k-2) → X) : Fin k → X :=
  Sum.elim b d ∘ (pairLayout s).symm

theorem fill_chosen (s : LegPair k) (b : Fin 2 → X) (d : Fin (k-2) → X) (i : Fin 2) :
    fillLegs s b d (s.val.orderEmbOfFin (leg_pair_card s) i)=b i := by
  change Sum.elim b d ((pairLayout s).symm (pairLayout s (.inl i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem fill_rest (s : LegPair k) (b : Fin 2 → X) (d : Fin (k-2) → X) :
    fillLegs s b d ∘ restLegs s=d := by
  funext i
  change Sum.elim b d ((pairLayout s).symm (pairLayout s (.inr i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem sum_fill_legs [Fintype X] (s : LegPair k) (f : (Fin k → X) → ℝ) :
    (∑ a,f a)=∑ b,∑ d,f (fillLegs s b d) := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin (k-2)) X).symm.trans
    ((pairLayout s).arrowCongr (Equiv.refl X))
  rw [←e.sum_comp,Fintype.sum_prod_type]
  rfl

theorem symmetric_fill (s t : LegPair k) (K : SlotArray X k) (hk : SlotSymmetric K)
    (b : Fin 2 → X) (d : Fin (k-2) → X) : K (fillLegs t b d)=K (fillLegs s b d) := by
  let p := (pairLayout t).symm.trans (pairLayout s)
  have e : fillLegs t b d=slotPerm p (fillLegs s b d) := by
    funext i
    change Sum.elim b d _=Sum.elim b d ((pairLayout s).symm (pairLayout s _))
    rw [Equiv.symm_apply_apply]
  rw [e,hk]

theorem symmetric_remaining (s : LegPair k) (K : SlotArray X k) (hk : SlotSymmetric K)
    (b : Fin 2 → X) : SlotSymmetric (fun d => K (fillLegs s b d)) := by
  intro p d
  let q := (pairLayout s).symm.trans (((Equiv.refl (Fin 2)).sumCongr p).trans (pairLayout s))
  have e : fillLegs s b (slotPerm p d)=slotPerm q (fillLegs s b d) := by
    funext i
    change Sum.elim b (slotPerm p d) _=Sum.elim b d ((pairLayout s).symm (pairLayout s _))
    rw [Equiv.symm_apply_apply]
    cases (pairLayout s).symm i <;> rfl
  dsimp only
  rw [e,hk]

end
end SlabHeat3D
