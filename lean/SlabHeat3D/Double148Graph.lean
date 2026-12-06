import SlabHeat3D.Cut148Source
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

abbrev Vertex148 := Bool × Bool
abbrev Side148 := Fin 6 → Bool

/-- The first bit chooses the copy. Edges 0 and 1 are the original
momentum edges. Edges 2 through 5 close the two internal pairs in
each copy. Only the last two edges go between the copies. -/
def start148 (r : Side148) : Fin 8 → Vertex148 :=
  ![(false,false),(true,false),(false,r 2),(false,r 4),(true,r 2),(true,r 4),(false,r 0),(false,r 1)]

def stop148 (r : Side148) : Fin 8 → Vertex148 :=
  ![(false,true),(true,true),(false,r 3),(false,r 5),(true,r 3),(true,r 5),(true,r 0),(true,r 1)]

theorem connectedDouble148 (r : Side148) : Connected (start148 r) (stop148 r) := by
  intro t ht h
  have e (b c : Bool) : (b,c) ∈ t ↔ (b,r 0) ∈ t := by
    have q : (b,false) ∈ t ↔ (b,true) ∈ t := by
      cases b
      · exact h 0
      · exact h 1
    cases c <;> cases r 0 <;> tauto
  obtain ⟨⟨i,j⟩,a⟩ := ht
  rintro ⟨k,l⟩
  apply (e k l).mpr
  have b := (e i j).mp a
  have c : (false,r 0) ∈ t ↔ (true,r 0) ∈ t := h 6
  cases i <;> cases k <;> tauto

theorem evenDouble148 (r : Side148) (h : ∀ c, (∑ i,if r i=c then 1 else 0 : ℕ)=3) :
    AllEven (start148 r) (stop148 r) univ := by
  rintro ⟨b,c⟩
  have t := h c
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at t
  suffices degree (start148 r) (stop148 r) univ (b,c)=4 by rw [this]; decide
  cases b <;> cases c <;>
    simp [degree,Fin.sum_univ_succ,start148,stop148] at t ⊢ <;> omega

end
end SlabHeat3D.EulerSum
