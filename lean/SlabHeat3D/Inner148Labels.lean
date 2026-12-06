import SlabHeat3D.Cross148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- j is the one remaining i label. The other two are in increasing
order, as required by the internal pair in (148). -/
def innerPair148 (j : Fin 3) : Kept148 :=
  ⟨univ.map (kept148 j),mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩

theorem innerPairs148_sum {X : Type*} [AddCommMonoid X] (f : Kept148 → X) :
    (∑ b ∈ pairsQuartic148 2,f b)=∑ j,f (innerPair148 j) := by
  symm
  apply sum_bij (fun j _ => innerPair148 j)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,(show ∀ j,count148 (univ.map (kept148 j))=2 by decide) j⟩
  · intro i _ j _ e
    have q : ∀ i j,univ.map (kept148 i)=univ.map (kept148 j) → i=j := by decide
    exact q i j (congrArg Subtype.val e)
  · intro b hb
    have q : ∀ t ∈ powersetCard 2 (univ : Finset (Fin 6)),count148 t=2 →
        ∃ j,univ.map (kept148 j)=t := by decide
    obtain ⟨j,w⟩ := q _ b.property (mem_filter.mp hb).2
    exact ⟨j,mem_univ _,Subtype.ext w⟩
  · intros; rfl

theorem innerPair148_order (j : Fin 3) (r : Fin 2) :
    retain148 (innerPair148 j) r=last148 (j.succAbove r) := by
  have m : ∀ j : Fin 3,∀ u,last148 (j.succAbove u) ∈ univ.map (kept148 j) := by decide
  have t : ∀ j : Fin 3,∀ u v : Fin 2,u<v → last148 (j.succAbove u)<last148 (j.succAbove v) := by decide
  exact congrFun (orderEmbOfFin_unique (mem_powersetCard.mp (innerPair148 j).property).2
    (f:=fun u => last148 (j.succAbove u)) (m j) (fun _ _ h => t j _ _ h)).symm r

theorem innerFree148_order (j : Fin 3) (r : Fin 4) :
    takeFour148 (innerPair148 j) r= ![0,1,2,last148 j] r := by
  have m : ∀ j,∀ u : Fin 4, ![0,1,2,last148 j] u ∈ (Finset.univ : Finset (Fin 6)) \ univ.map (kept148 j) := by decide
  have t : ∀ j,∀ u v : Fin 4,u<v → ![0,1,2,last148 j] u < ![0,1,2,last148 j] v := by decide
  exact congrFun (orderEmbOfFin_unique (rest148_card (innerPair148 j))
    (f:= ![0,1,2,last148 j]) (m j) (fun _ _ h => t j _ _ h)).symm r

theorem innerSign148 (v : Fin 4) (j : Fin 3) :
    sign44 v*(sign44 (pairedTail v j)*(sign44 (pairedTail v (j.succAbove 0))*
      sign44 (pairedTail v (j.succAbove 1))))= -1 := by
  have e := sign44_product v j
  fin_cases j
  · exact e
  · exact e
  · conv_lhs => rhs; rhs; rw [mul_comm]
    exact e

end
end SlabHeat3D.EulerSum
