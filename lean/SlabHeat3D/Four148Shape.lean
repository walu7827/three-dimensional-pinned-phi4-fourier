import SlabHeat3D.Four148Collect
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

private def flag148 (j : Fin 6) : ℕ := if j.val<3 then 0 else 1

private theorem flags148 (r : Finset (Fin 6)) : count148 r=∑ j ∈ r,flag148 j := by
  have e : ∀ t : Finset (Fin 6),count148 t=∑ j ∈ t,flag148 j := by decide
  exact e r

/-- In increasing order, the last two contracted legs always come
from i. The middle choice decides which diagonal is read. -/
theorem shapeFour148 (b : Kept148) (h : count148 (rest148 b)=2 ∨ count148 (rest148 b)=3) :
    place148 (takeFour148 b 2)=false ∧ place148 (takeFour148 b 3)=false ∧
    place148 (retain148 b 0)=true ∧
    ((place148 (takeFour148 b 1)=true ∧ place148 (retain148 b 1)=false) ∨
     (place148 (takeFour148 b 1)=false ∧ place148 (retain148 b 1)=true)) := by
  let x := (rest148 b).orderEmbOfFin (rest148_card b)
  let y := b.val.orderEmbOfFin (mem_powersetCard.mp b.property).2
  have e : (∑ i,flag148 (x i))=count148 (rest148 b) := by
    rw [flags148,←map_orderEmbOfFin_univ _ (rest148_card b),sum_map]
    rfl
  have f : (∑ i,flag148 (x i))+(∑ i,flag148 (y i))=3 := by
    have t := sum_sdiff (f:=flag148) (subset_univ b.val)
    change (∑ j ∈ rest148 b,flag148 j)+(∑ j ∈ b.val,flag148 j)=3 at t
    rw [←taken148,←show univ.map (retain148 b)=b.val from map_orderEmbOfFin_univ _ _,
      sum_map,sum_map] at t
    exact t
  have q : ∀ j,place148 j=decide (j.val<3) := by decide
  change place148 (x 2)=false ∧ place148 (x 3)=false ∧ place148 (y 0)=true ∧
    ((place148 (x 1)=true ∧ place148 (y 1)=false) ∨
     (place148 (x 1)=false ∧ place148 (y 1)=true))
  have x₁ : (x 0).val<(x 1).val := x.strictMono (by decide : (0 : Fin 4)<1)
  have x₂ : (x 1).val<(x 2).val := x.strictMono (by decide : (1 : Fin 4)<2)
  have x₃ : (x 2).val<(x 3).val := x.strictMono (by decide : (2 : Fin 4)<3)
  have y₁ : (y 0).val<(y 1).val := y.strictMono (by decide : (0 : Fin 2)<1)
  simp only [Fin.sum_univ_four,Fin.sum_univ_two,flag148] at e f
  simp only [q,decide_eq_true_eq,decide_eq_false_iff_not]
  split_ifs at e f <;> omega

theorem rightFour148 (j : Fin 6) (h : place148 j=false) :
    ∃ i,j=last148 i := by
  have e : ∀ j,place148 j=false → ∃ i,j=last148 i := by decide
  exact e j h

end
end SlabHeat3D.EulerSum
