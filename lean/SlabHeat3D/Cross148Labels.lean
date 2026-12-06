import SlabHeat3D.Quartic148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- For an internal il pair the retained order is l,l,i,i.
The second internal label is a different original leg from v. -/
theorem crossLabels148 (b : Kept148) (h : count148 b.val=1) :
    place148 (retain148 b 0)=true ∧
    (∃ w,retain148 b 1=last148 w) ∧
    place148 (takeFour148 b 1)=true ∧
    place148 (takeFour148 b 2)=false ∧ place148 (takeFour148 b 3)=false := by
  have t := (pairCount148 b).2
  obtain ⟨x,y,z,u⟩ := shapeFour148 b (.inl (by omega))
  have q : ∀ t : Finset (Fin 6),t.card=2 → count148 t=1 →
      ∀ i ∈ t,∀ j ∈ t,i.val<j.val → place148 j=false := by decide
  have r := (mem_powersetCard.mp b.property).2
  have j : place148 (retain148 b 1)=false := q _ r h _ (orderEmbOfFin_mem _ r 0)
    _ (orderEmbOfFin_mem _ r 1) ((b.val.orderEmbOfFin r).strictMono (by decide : (0:Fin 2)<1))
  exact ⟨z,rightFour148 _ j,(u.resolve_right fun v => by simp [j] at v).1,x,y⟩

theorem crossDistinct148 (v : Fin 4) (w : Fin 3) (h : v=3) : pairedTail v w≠3 := by
  have m : pairedTail v w ∈ univ.map (pairedTail v) := mem_map.mpr ⟨w,mem_univ _,rfl⟩
  rw [paired_tail_map,mem_erase] at m
  exact fun e => m.1 (e.trans h.symm)

end
end SlabHeat3D.EulerSum
