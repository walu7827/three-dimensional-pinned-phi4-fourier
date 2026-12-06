import SlabHeat3D.Double148Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

local notation "Legs" => Finset (Fin 6)
abbrev Kept148 := External148 2

def rest148 (b : Kept148) : Legs := univ \ b.val

theorem rest148_card (b : Kept148) : (rest148 b).card=4 := by
  rw [rest148,card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp b.property).2]
  decide

theorem rest148_nonempty (b : Kept148) : (rest148 b).Nonempty :=
  card_pos.mp (by rw [rest148_card]; decide)

def choices148 (b : Kept148) : Finset Legs :=
  ((rest148 b).powersetCard 2).filter ((rest148 b).min' (rest148_nonempty b) ∈ ·)

abbrev First148 (b : Kept148) := ↥(choices148 b)

def first148 (b : Kept148) (t : First148 b) : Kept148 :=
  ⟨t.val,mem_powersetCard.mpr ⟨subset_univ _,
    (mem_powersetCard.mp (mem_filter.mp t.property).1).2⟩⟩

def second148 (b : Kept148) (t : First148 b) : Kept148 :=
  ⟨rest148 b \ t.val,mem_powersetCard.mpr ⟨subset_univ _,by
    obtain ⟨u,c⟩ := mem_powersetCard.mp (mem_filter.mp t.property).1
    rw [card_sdiff_of_subset u,rest148_card,c]⟩⟩

theorem kept148_set (b : Kept148) : b.val={retain148 b 0,retain148 b 1} := by
  have h : univ.map (retain148 b)=b.val := map_orderEmbOfFin_univ _ _
  rw [←h,show (univ : Finset (Fin 2))={0,1} by decide,map_insert,map_singleton]

def orderLegs148 (b : Kept148) (t : First148 b) : Equiv.Perm (Fin 6) :=
  let f : Fin 6 → Fin 6 := ![retain148 b 0,retain148 b 1,
    retain148 (first148 b t) 0,retain148 (first148 b t) 1,
    retain148 (second148 b t) 0,retain148 (second148 b t) 1]
  Equiv.ofBijective f (Fintype.bijective_iff_surjective_and_card f |>.mpr ⟨by
    intro i
    by_cases a : i ∈ b.val
    · rw [kept148_set] at a
      rcases mem_insert.mp a with e|e
      · exact ⟨0,e.symm⟩
      · exact ⟨1,(mem_singleton.mp e).symm⟩
    by_cases c : i ∈ t.val
    · change i ∈ (first148 b t).val at c
      rw [kept148_set] at c
      rcases mem_insert.mp c with e|e
      · exact ⟨2,e.symm⟩
      · exact ⟨3,(mem_singleton.mp e).symm⟩
    have d : i ∈ (second148 b t).val :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a⟩,c⟩
    rw [kept148_set] at d
    rcases mem_insert.mp d with e|e
    · exact ⟨4,e.symm⟩
    · exact ⟨5,(mem_singleton.mp e).symm⟩,rfl⟩)

end
end SlabHeat3D.EulerSum
