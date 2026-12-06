import SlabHeat3D.DiagonalDriftSecondLine
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {Z : Type*} {k : ℕ}

def readLeg (s : LegPair k) : Fin 2 → Fin k := s.val.orderEmbOfFin (leg_pair_card s)

theorem sum_read_legs (s : LegPair k) (f : Fin k → ℂ) :
    (∑ h ∈ s.val,f h)=f (readLeg s 0)+f (readLeg s 1) := by
  have e := sum_map univ (s.val.orderEmbOfFin (leg_pair_card s)).toEmbedding f
  rw [map_orderEmbOfFin_univ,Fin.sum_univ_two] at e
  exact e

theorem fill_update (s : LegPair k) (b : Fin 2 → Z) (t : Fin (k-2) → Z)
    (h : Fin 2) (x : Z) :
    Function.update (fillLegs s b t) (readLeg s h) x=fillLegs s (Function.update b h x) t := by
  funext j
  obtain ⟨i,rfl⟩ := (pairLayout s).surjective j
  cases i with
  | inl i =>
    change Function.update _ _ _ (readLeg s i)=fillLegs _ _ _ (readLeg s i)
    by_cases e : i=h
    · subst i
      rw [Function.update_self]
      unfold readLeg
      rw [fill_chosen,Function.update_self]
    have ne : readLeg s i≠readLeg s h := (s.val.orderEmbOfFin (leg_pair_card s)).injective.ne e
    rw [Function.update_of_ne ne]
    unfold readLeg
    rw [fill_chosen,fill_chosen,Function.update_of_ne e]
  | inr i =>
    have ne : pairLayout s (.inr i)≠readLeg s h :=
      (pairLayout s).injective.ne (show (Sum.inr i : Fin 2 ⊕ Fin (k-2))≠.inl h by simp)
    rw [Function.update_of_ne ne]
    exact (congrFun (fill_rest s b t) i).trans (congrFun (fill_rest s _ t) i).symm

theorem sum_two_coordinates [Fintype Z] (f : (Fin 2 → Z) → ℂ) :
    (∑ a,f a)=∑ x,∑ y,f ![x,y] := by
  rw [←Equiv.sum_comp (finTwoArrowEquiv Z).symm,Fintype.sum_prod_type]
  rfl

theorem update_first_coordinate (x y r : Z) :
    Function.update ![x,y] (0 : Fin 2) r=![r,y] := by
  funext i; fin_cases i <;> simp [Function.update]

theorem update_second_coordinate (x y r : Z) :
    Function.update ![x,y] (1 : Fin 2) r=![x,r] := by
  funext i; fin_cases i <;> simp [Function.update]

end
end SlabHeat3D
