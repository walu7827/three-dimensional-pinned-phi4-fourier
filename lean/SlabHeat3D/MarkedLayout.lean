import SlabHeat3D.FullGradeComparison
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- Two ordered marked legs and all remaining labels, in any order.
Neither the coefficient nor its unmarked legs need to be symmetric. -/
abbrev MarkLayout (k d : ℕ) := Fin 2 ⊕ Fin d ≃ Fin k

def putMarks {X : Type*} (e : MarkLayout k d) (a : Fin 2 → X) (v : Fin d → X) :=
  Sum.elim a v ∘ e.symm

theorem sum_marks {X Y : Type*} [Fintype X] [AddCommMonoid Y] (e : MarkLayout k d)
    (f : (Fin k → X) → Y) :
    (∑ a,f a)=∑ b,∑ v,f (putMarks e b v) := by
  let u := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin d) X).symm.trans
    (e.arrowCongr (Equiv.refl X))
  rw [←u.sum_comp,Fintype.sum_prod_type]
  rfl

theorem tensor_marks {X : Type*} (A : X → X → ℝ) (e : MarkLayout k d)
    (a b : Fin 2 → X) (v w : Fin d → X) :
    tensorEntry A (putMarks e a v) (putMarks e b w)=tensorEntry A a b*tensorEntry A v w := by
  unfold tensorEntry
  rw [←e.prod_comp,Fintype.prod_sum_type]
  simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

def markedSet (e : MarkLayout k d) : LegPair k :=
  ⟨univ.map (Function.Embedding.inl.trans e.toEmbedding),
    mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩

theorem marked_layout_order (e : MarkLayout k (k-2)) :
    ∃ (p : Equiv.Perm (Fin 2)) (q : Equiv.Perm (Fin (k-2))),
      (Equiv.sumCongr p q).trans (pairLayout (markedSet e))=e := by
  let s := markedSet e
  have a (i : Fin 2) : e (.inl i) ∈ s.val :=
    mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have b (i : Fin (k-2)) : e (.inr i) ∈ s.valᶜ := by
    apply mem_compl.mpr
    intro h
    obtain ⟨j,_,t⟩ := mem_map.mp h
    exact Sum.inl_ne_inr (e.injective (show e (.inl j)=e (.inr i) from t))
  let p := fun i => (s.val.orderIsoOfFin (leg_pair_card s)).symm ⟨_,a i⟩
  let q := fun i => (s.valᶜ.orderIsoOfFin (remaining_card s)).symm ⟨_,b i⟩
  have hp (i) : pairLayout s (.inl (p i))=e (.inl i) := by
    change ((s.val.orderIsoOfFin (leg_pair_card s)) (p i)).val=_
    simp [p]
  have hq (i) : pairLayout s (.inr (q i))=e (.inr i) := by
    change ((s.valᶜ.orderIsoOfFin (remaining_card s)) (q i)).val=_
    simp [q]
  have ip : Function.Injective p := by
    intro i j h
    exact Sum.inl.inj (e.injective ((hp i).symm.trans ((congrArg
      (fun v => pairLayout s (.inl v)) h).trans (hp j))))
  have iq : Function.Injective q := by
    intro i j h
    exact Sum.inr.inj (e.injective ((hq i).symm.trans ((congrArg
      (fun v => pairLayout s (.inr v)) h).trans (hq j))))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp ip),
    Equiv.ofBijective q (Finite.injective_iff_bijective.mp iq),?_⟩
  apply Equiv.ext; intro i
  cases i with
  | inl i => exact hp i
  | inr i => exact hq i

end
end SlabHeat3D
