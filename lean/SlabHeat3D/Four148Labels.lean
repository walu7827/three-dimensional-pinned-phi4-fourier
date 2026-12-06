import SlabHeat3D.Four148Weight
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

def takeFour148 (b : Kept148) : Fin 4 ↪ Fin 6 :=
  ((rest148 b).orderEmbOfFin (rest148_card b)).toEmbedding

theorem taken148 (b : Kept148) : univ.map (takeFour148 b)=rest148 b :=
  map_orderEmbOfFin_univ _ _

theorem firstFour148 (b : Kept148) : takeFour148 b 0 ∈ ({0,1,2} : Finset (Fin 6)) := by
  have t : ∀ r : Finset (Fin 6),r.card=4 → ∀ h : r.Nonempty,
      r.min' h ∈ ({0,1,2} : Finset (Fin 6)) := by decide
  exact (orderEmbOfFin_zero (rest148_card b) (by decide)).symm ▸
    t _ (rest148_card b) (rest148_nonempty b)

def splitFour148 (X : Type*) [Fintype X] (b : Kept148) :
    (Fin 6 → X) ≃ (Fin 2 → X) × (Fin 4 → X) :=
  Equiv.ofBijective (fun u => (u ∘ retain148 b,u ∘ takeFour148 b))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v e
      funext i
      by_cases h : i ∈ b.val
      · rw [←show univ.map (retain148 b)=b.val from map_orderEmbOfFin_univ _ _] at h
        obtain ⟨j,_,rfl⟩ := mem_map.mp h
        exact congrFun (congrArg Prod.fst e) j
      · have k : i ∈ rest148 b := mem_sdiff.mpr ⟨mem_univ _,h⟩
        rw [←taken148] at k
        obtain ⟨j,_,rfl⟩ := mem_map.mp k
        exact congrFun (congrArg Prod.snd e) j,by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,←pow_add]⟩)

theorem splitFour148_prod (b : Kept148) (F : Fin 6 → ℂ) :
    (∏ i,F i)=(∏ i,F (retain148 b i))*∏ i,F (takeFour148 b i) := by
  rw [←prod_map,←prod_map,taken148,show univ.map (retain148 b)=b.val from
    map_orderEmbOfFin_univ _ _,mul_comm]
  exact (prod_sdiff (subset_univ _)).symm

theorem anchorRow148 (V : Root) (A : Mat) (t : ℝ) (v : Fin 4) (b : Kept148)
    (f : Bool → S) :
    legs148 V A t v (takeFour148 b 0) (f (place148 (takeFour148 b 0)))=
      fun j => (energyPositionRow V⁻¹ (f true) j:ℂ) := by
  generalize h : takeFour148 b 0=i
  have c := firstFour148 b
  rw [h] at c
  simp only [Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl|rfl <;> rfl

end
end SlabHeat3D.EulerSum
