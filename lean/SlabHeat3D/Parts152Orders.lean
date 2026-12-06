import SlabHeat3D.Parts152Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

private abbrev Index := Fin 4 × Fin 3
private def second (j : Index) := pairedTail j.1 j.2
private def left (j : Index) := pairedTail j.1 (pairedTail j.2 0)
private def right (j : Index) := pairedTail j.1 (pairedTail j.2 1)
private def flip (j : Index) : Index :=
  (second j,⟨((Equiv.swap 0 (second j) j.1).val-1)%3,Nat.mod_lt _ (by decide)⟩)

/-- Exchange the differentiated label and the contracted label.
The surviving tensor can be transposed by this change of order. -/
theorem collect152_orders {X : Type} [AddCommMonoid X]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X)
    (h : ∀ v w y z,f v w y z=f v w z y) :
    (∑ j : Fin 4 × Fin 3,f j.1 (pairedTail j.1 j.2)
      (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1)))=
      collect152 (fun v w y z => f v w y z+f w v y z) := by
  have inv : ∀ j,flip (flip j)=j := by decide
  have order : ∀ j,(j.1<second j) ↔ ¬((flip j).1<second (flip j)) := by decide
  have rows : ∀ j,second (flip j)=j.1 ∧
      ((left (flip j)=left j ∧ right (flip j)=right j) ∨
       (left (flip j)=right j ∧ right (flip j)=left j)) := by decide
  let g := fun j => f j.1 (second j) (left j) (right j)
  change (∑ j,g j)=∑ j ∈ labels152,(g j+f (second j) j.1 (left j) (right j))
  rw [←sum_filter_add_sum_filter_not univ (fun j => j.1<second j) g,sum_add_distrib]
  refine congrArg₂ (·+·) rfl (Eq.symm (sum_bij (fun j _ => flip j) ?_ ?_ ?_ ?_))
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(order j).mp (mem_filter.mp hj).2⟩
  · exact fun i _ j _ e => (inv i).symm.trans ((congrArg flip e).trans (inv j))
  · intro j hj
    refine ⟨flip j,mem_filter.mpr ⟨mem_univ _,(order (flip j)).mpr ?_⟩,inv j⟩
    rw [inv]
    exact (mem_filter.mp hj).2
  · intro j _
    unfold g
    rw [(rows j).1]
    change _=f (second j) j.1 (left (flip j)) (right (flip j))
    rcases (rows j).2 with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,h (second j) j.1 (left j) (right j)]

end
end SlabHeat3D.EulerSum
