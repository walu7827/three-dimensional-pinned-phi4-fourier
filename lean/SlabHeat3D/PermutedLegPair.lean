import SlabHeat3D.DiagonalDriftForm
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {k : ℕ} {Z : Type*}

def permLegPair (p : Equiv.Perm (Fin k)) : Equiv.Perm (LegPair k) :=
  Equiv.ofBijective (fun s =>
    ⟨s.val.map p.toEmbedding,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,leg_pair_card]⟩⟩)
    (Finite.injective_iff_bijective.mp (by
      intro s t e
      exact Subtype.ext (map_inj.mp (congrArg Subtype.val e))))

theorem perm_pair_mem (p : Equiv.Perm (Fin k)) (s : LegPair k) (i : Fin k) :
    p i ∈ (permLegPair p s).val ↔ i ∈ s.val :=
  mem_map' p.toEmbedding

theorem chosen_permutation (p : Equiv.Perm (Fin k)) (s : LegPair k) :
    ∃ q : Equiv.Perm (Fin 2),∀ j,
      (permLegPair p s).val.orderEmbOfFin (leg_pair_card _) (q j)=
        p (s.val.orderEmbOfFin (leg_pair_card s) j) := by
  let t := permLegPair p s
  have e (j : Fin 2) : ∃ i,t.val.orderEmbOfFin (leg_pair_card t) i=
      p (s.val.orderEmbOfFin (leg_pair_card s) j) := by
    have m : p (s.val.orderEmbOfFin (leg_pair_card s) j) ∈
        univ.map (t.val.orderEmbOfFin (leg_pair_card t)).toEmbedding := by
      rw [map_orderEmbOfFin_univ]
      exact (perm_pair_mem p s _).mpr (s.val.orderEmbOfFin_mem _ j)
    obtain ⟨i,_,h⟩ := mem_map.mp m
    exact ⟨i,h⟩
  choose f hf using e
  have inj : Function.Injective f := by
    intro i j eq
    apply (s.val.orderEmbOfFin (leg_pair_card s)).injective
    apply p.injective
    rw [←hf,←hf,eq]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

theorem perm_fill_pair (p : Equiv.Perm (Fin k)) (s : LegPair k) (q : Equiv.Perm (Fin 2))
    (hq : ∀ j,(permLegPair p s).val.orderEmbOfFin (leg_pair_card _) (q j)=
      p (s.val.orderEmbOfFin (leg_pair_card s) j)) (a : Fin k → Z) (b : Fin 2 → Z) :
    fillLegs s (slotPerm q b) (slotPerm p a ∘ restLegs s)=
      slotPerm p (fillLegs (permLegPair p s) b (a ∘ restLegs (permLegPair p s))) := by
  funext i
  by_cases hi : i ∈ s.val
  · have m : i ∈ univ.map (s.val.orderEmbOfFin (leg_pair_card s)).toEmbedding := by
      rw [map_orderEmbOfFin_univ]; exact hi
    obtain ⟨j,_,eq⟩ := mem_map.mp m
    change s.val.orderEmbOfFin (leg_pair_card s) j=i at eq
    subst i
    rw [fill_chosen]
    change b (q j)=fillLegs _ _ _ (p _)
    rw [←hq,fill_chosen]
  rw [untouched_leg _ _ _ hi]
  exact (untouched_leg (permLegPair p s) b a (mt (perm_pair_mem p s i).mp hi)).symm

end
end SlabHeat3D
