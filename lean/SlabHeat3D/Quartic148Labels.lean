import SlabHeat3D.Four148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- In the quartic term the pair is internal. Its complement gives
the four retained labels in exactly the order used by collect148. -/
def complement148 : Kept148 ≃ External148 4 where
  toFun b := ⟨rest148 b,mem_powersetCard.mpr ⟨subset_univ _,rest148_card b⟩⟩
  invFun b := ⟨univ \ b.val,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp b.property).2]
    decide⟩⟩
  left_inv b := Subtype.ext (by simp [rest148])
  right_inv b := Subtype.ext (by simp [rest148])

def pairsQuartic148 (r : ℕ) :=
  Finset.univ.filter (fun b : Kept148 => count148 b.val=r)

theorem pairCount148 (b : Kept148) :
    count148 b.val≤2 ∧ count148 b.val+count148 (rest148 b)=3 := by
  have h : ∀ x ∈ powersetCard 2 (univ : Finset (Fin 6)),
      count148 x≤2 ∧ count148 x+count148 (univ \ x)=3 := by decide
  exact h b.val b.property

theorem leftPair148 (b : Kept148) (h : count148 b.val=0) :
    place148 (retain148 b 0)=true ∧ place148 (retain148 b 1)=true ∧
      ∀ j : Fin 3,takeFour148 b j.succ=last148 j := by
  have q := (pairCount148 b).2
  have r : count148 (rest148 b)=3 := by omega
  obtain ⟨_,_,x,_⟩ := shapeFour148 b (.inr r)
  have free (i : Fin 6) (hi : i ∈ b.val) : place148 i=true := by
    have t : ∀ u : Finset (Fin 6),count148 u=0 → ∀ j ∈ u,place148 j=true := by decide
    exact t _ h _ hi
  refine ⟨x,free _ (orderEmbOfFin_mem _ _ _),?_⟩
  let e := (rest148 b).orderEmbOfFin (rest148_card b)
  have a : (e 0).val<(e 1).val := e.strictMono (by decide : (0:Fin 4)<1)
  have c : (e 1).val<(e 2).val := e.strictMono (by decide : (1:Fin 4)<2)
  have d : (e 2).val<(e 3).val := e.strictMono (by decide : (2:Fin 4)<3)
  have t : (e 1).val≥3 := by
    by_contra! k
    have z : last148 0 ∈ rest148 b := mem_sdiff.mpr ⟨mem_univ _,fun u => by
      have := free _ u
      contradiction⟩
    have more (j : Fin 3) : last148 j ∈ rest148 b := mem_sdiff.mpr ⟨mem_univ _,fun u => by
      have g := free _ u
      fin_cases j <;> contradiction⟩
    have all : ({3,4,5} : Finset (Fin 6)) ⊆ rest148 b := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact z
      · exact more 1
      · exact more 2
    have w : ∀ u : Finset (Fin 6),u.card=4 → {3,4,5} ⊆ u →
        ∀ i ∈ u,∀ j ∈ u,i.val<j.val → 3≤j.val := by decide
    exact (not_le.mpr k) (w _ (rest148_card b) all _ (orderEmbOfFin_mem _ _ 0)
      _ (orderEmbOfFin_mem _ _ 1) a)
  intro j
  change e j.succ=_
  apply Fin.ext
  fin_cases j
  · change (e 1).val=3
    omega
  · change (e 2).val=4
    omega
  · change (e 3).val=5
    omega

end
end SlabHeat3D.EulerSum
