import SlabHeat3D.AppellRatio
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {α : Type*} [DecidableEq α]

/-- For four labels, the block containing i chooses one pair and the
complement is the other pair. Each unordered pairing occurs just once. -/
def double148 (d : Finset α → ℝ) (b : Finset α) (i : α) :=
  ∑ t ∈ (b.powersetCard 2).filter (i ∈ ·),d t*d (b \ t)

theorem ratio148_four {r : Finset α → ℝ} (one : r ∅=1)
    (odd : ∀ b : Finset α,Odd b.card → partitionCumulant r b=0)
    {d : Finset α → ℝ} (pair : ∀ b : Finset α,b.card=2 → r b=d b)
    {b : Finset α} (four : b.card=4) {i : α} (hi : i ∈ b) :
    r b=partitionCumulant r b+double148 d b i := by
  have e := congrFun (recover_mark i r one) b
  rw [show markMoment i r b=r b by simp [markMoment,hi],subsetProduct,
    ←sum_erase_add _ _ (show b ∈ b.powerset by simp),sdiff_self,Finset.bot_eq_empty,one,
    mul_one,show markMoment i (partitionCumulant r) b=partitionCumulant r b by simp [markMoment,hi],
    add_comm] at e
  rw [←e,double148]
  congr 1
  let t := (b.powersetCard 2).filter (i ∈ ·)
  have sub : t ⊆ b.powerset.erase b := by
    intro v hv
    obtain ⟨h,_⟩ := mem_filter.mp hv
    obtain ⟨u,k⟩ := mem_powersetCard.mp h
    exact mem_erase.mpr ⟨fun z => by rw [z,four] at k; contradiction,mem_powerset.mpr u⟩
  rw [←sum_subset sub]
  · apply sum_congr rfl
    intro v hv
    obtain ⟨h,j⟩ := mem_filter.mp hv
    obtain ⟨u,k⟩ := mem_powersetCard.mp h
    have c := card_sdiff_of_subset u
    rw [markMoment,if_pos j,one_mul,pair_log_of_singleton_zero r one
      (fun z hz => odd z (by rw [hz]; decide)) k,pair v k,pair _ (by omega)]
  · intro v hv hn
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    by_cases j : i ∈ v
    · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,ne⟩)
      have pos := card_pos.mpr (show v.Nonempty from ⟨i,j⟩)
      have k : v.card≠2 := fun z => hn (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨mem_powerset.mp h,z⟩,j⟩)
      have o : Odd v.card := by rw [Nat.odd_iff]; omega
      simp [markMoment,odd v o]
    · simp [markMoment,j]

/-- Split by the number of external labels. The empty external set
is kept until reflection is applied to the full tensor. -/
theorem six148_split (f r : Finset (Fin 6) → ℝ) (one : r ∅=1)
    (odd : ∀ b : Finset (Fin 6),Odd b.card → r b=0) :
    subsetProduct f r univ=f univ+
      (∑ b ∈ powersetCard 4 univ,f b*r (univ \ b))+
      (∑ b ∈ powersetCard 2 univ,f b*r (univ \ b))+f ∅*r univ := by
  let u := (Finset.univ : Finset (Fin 6))
  let g := fun b => f b*r (u \ b)
  have h (k : ℕ) (hk : k=1 ∨ k=3 ∨ k=5) : (∑ b ∈ powersetCard k u,g b)=0 := by
    apply sum_eq_zero
    intro b hb
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hb
    have v : Odd (u \ b).card := by
      rw [card_sdiff_of_subset sub,show u.card=6 by simp [u],Nat.odd_iff]
      omega
    simp [g,odd _ v]
  have full : powersetCard 6 u={u} := by
    ext b
    rw [mem_powersetCard,Finset.mem_singleton]
    have c : u.card=6 := by simp [u]
    exact ⟨fun d => Finset.eq_of_subset_of_card_le d.1 (by omega),by rintro rfl; exact ⟨fun _ h => h,c⟩⟩
  change (∑ b ∈ u.powerset,g b)=_
  rw [sum_powerset,show u.card=6 by simp [u] ]
  simp only [sum_range_succ,sum_range_zero,full,h 1 (by decide),h 3 (by decide),h 5 (by decide),
    powersetCard_zero,sum_singleton]
  simp only [g,u,sdiff_empty,sdiff_self,Finset.bot_eq_empty,one,mul_one]
  ring

end
end SlabHeat3D.EulerSum
