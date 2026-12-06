import SlabHeat3D.TailDriftForm
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {k : ℕ} {Z : Type*}

/-- Lift a pair on the tail past the differentiated label h. -/
def skipPair (h : Fin (k+1)) (s : LegPair k) : LegPair (k+1) :=
  ⟨s.val.map h.succAboveOrderEmb.toEmbedding,
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,leg_pair_card]⟩⟩

theorem skip_chosen (h : Fin (k+1)) (s : LegPair k) (i : Fin 2) :
    (skipPair h s).val.orderEmbOfFin (leg_pair_card _) i=
      h.succAbove (s.val.orderEmbOfFin (leg_pair_card s) i) := by
  have e := orderEmbOfFin_unique (leg_pair_card (skipPair h s))
    (f:=fun j => h.succAbove (s.val.orderEmbOfFin (leg_pair_card s) j))
    (fun j => mem_map.mpr ⟨_,s.val.orderEmbOfFin_mem _ j,rfl⟩)
    (h.succAboveOrderEmb.strictMono.comp (s.val.orderEmbOfFin (leg_pair_card s)).strictMono)
  exact congrFun e.symm i

theorem skip_avoids (h : Fin (k+1)) (s : LegPair k) : h ∉ (skipPair h s).val := by
  intro e
  obtain ⟨j,_,eq⟩ := mem_map.mp e
  exact h.succAbove_ne j eq

theorem sum_skip_pairs (h : Fin (k+1)) (f : LegPair (k+1) → ℂ) :
    (∑ s : LegPair (k+1) with h ∉ s.val,f s)=∑ s : LegPair k,f (skipPair h s) := by
  symm
  apply sum_bij (fun s _ => skipPair h s)
  · exact fun s _ => mem_filter.mpr ⟨mem_univ _,skip_avoids h s⟩
  · intro s _ t _ e
    exact Subtype.ext (map_inj.mp (congrArg Subtype.val e))
  · intro t ht
    have ne := (mem_filter.mp ht).2
    let s := univ.filter (fun i => h.succAbove i ∈ t.val)
    have e : s.map h.succAboveOrderEmb.toEmbedding=t.val := by
      ext i
      rw [mem_map]
      constructor
      · rintro ⟨j,hj,rfl⟩; exact (mem_filter.mp hj).2
      · intro hi
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠h by rintro rfl; exact ne hi)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have c : s.card=2 := by
      rw [←card_map (f:=h.succAboveOrderEmb.toEmbedding),e,leg_pair_card]
    exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,c⟩⟩,mem_univ _,Subtype.ext e⟩
  · exact fun _ _ => rfl

def insertLeg (h : Fin (k+1)) (x : Z) (t : Fin k → Z) : Fin (k+1) → Z :=
  h.insertNth (α:=fun _ => Z) x t

theorem insert_same (h : Fin (k+1)) (x : Z) (t : Fin k → Z) : insertLeg h x t h=x :=
  Fin.insertNth_apply_same (α:=fun _ => Z) _ _ _

theorem insert_other (h : Fin (k+1)) (x : Z) (t : Fin k → Z) (i : Fin k) :
    insertLeg h x t (h.succAbove i)=t i :=
  Fin.insertNth_apply_succAbove (α:=fun _ => Z) _ _ _ _

theorem insert_symmetric {K : (Fin (k+1) → Z) → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (h : Fin (k+1)) (x : Z) (t : Fin k → Z) :
    K (insertLeg h x t)=headSlices K x t := by
  let f := slotCons h h.succAbove
  have sur : Function.Surjective f := by
    intro i
    by_cases e : i=h
    · exact ⟨0,by simp [f,e]⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact ⟨j.succ,by simp [f,slotCons]⟩
  let p := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp sur)
  have e : slotPerm p (insertLeg h x t)=slotCons x t := by
    funext i
    change insertLeg h x t (f i)=_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f,insert_same]
    · simp [f,slotCons,insert_other]
  exact (hk p _).symm.trans (congrArg K e)

end
end SlabHeat3D
