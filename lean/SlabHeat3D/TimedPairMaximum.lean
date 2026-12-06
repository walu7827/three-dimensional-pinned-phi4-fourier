import SlabHeat3D.TimedReading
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


private def timedValues (B : Mat) (h : ℝ) (K : ComplexSlots J k) : Finset ℝ := by
  classical
  exact insert 0 (univ.image (fun z : LegPair k × Bool × Bool =>
    cLength (timedRead B h (pairLayout z.1) ![z.2.1,z.2.2] K)/Real.sqrt V))

private theorem zero_mem (B : Mat) (h : ℝ) (K : ComplexSlots J k) :
    0 ∈ timedValues B h K := by
  classical
  exact mem_insert_self _ _

/-- R20 p₂(K;h). The common site is summed along with all free
coordinates before taking the maximum. -/
def pairAtTime (B : Mat) (h : ℝ) (K : ComplexSlots J k) :=
  (timedValues B h K).max' ⟨0,zero_mem B h K⟩

theorem pair_at_time_nonneg (B : Mat) (h : ℝ) (K : ComplexSlots J k) :
    0≤pairAtTime B h K := le_max' _ _ (zero_mem B h K)

theorem pair_at_time_le (B : Mat) (h : ℝ) (K : ComplexSlots J k) {r : ℝ} (hr : 0≤r)
    (a : ∀ s : LegPair k,∀ p q,cLength (timedRead B h (pairLayout s) ![p,q] K)/Real.sqrt V≤r) :
    pairAtTime B h K≤r := by
  classical
  apply max'_le; intro y hy
  rcases mem_insert.mp hy with e | m
  · exact e ▸ hr
  obtain ⟨⟨s,p,q⟩,_,rfl⟩ := mem_image.mp m
  exact a s p q

theorem ordered_read_le (B : Mat) (h : ℝ) (K : ComplexSlots J k) (s : LegPair k)
    (p q : Bool) :
    cLength (timedRead B h (pairLayout s) ![p,q] K)/Real.sqrt V≤pairAtTime B h K := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨(s,p,q),mem_univ _,rfl⟩)

theorem pair_time_zero (B : Mat) (K : ComplexSlots J k) :
    pairAtTime B 0 K=pairAtZero B⁻¹ K := by
  apply le_antisymm
  · apply pair_at_time_le _ _ _ (pair_at_zero_nonneg _ _)
    intro s p q; rw [timed_read_zero]; exact same_site_le _ _ _ _ _
  · apply pair_at_zero_le _ _ (pair_at_time_nonneg _ _ _)
    intro s p q; rw [←timed_read_zero]; exact ordered_read_le _ _ _ _ _ _

/-- An arbitrary unsymmetrized term may put either marked slot first
and permute all free labels. Neither operation costs a factor. -/
theorem timed_read_le (B : Mat) (h : ℝ) (K : ComplexSlots J k)
    (e : MarkLayout k d) (c : Fin 2 → Bool) :
    cLength (timedRead B h e c K)/Real.sqrt V≤pairAtTime B h K := by
  have card := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have eq : d=k-2 := by omega
  subst d
  obtain ⟨p,q,a⟩ := marked_layout_order e
  let s := markedSet e
  have t : cLength (timedRead B h e c K)=cLength (timedRead B h (pairLayout s) (c ∘ p.symm) K) := by
    unfold cLength cMass
    congr 1
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    have z := timed_read_reorder B h (pairLayout s) p q c K
    change (Equiv.sumCongr p q).trans (pairLayout s)=e at a
    rw [a] at z
    simp_rw [z]
    exact (slotPerm q.symm).sum_comp (fun v => ∑ i,‖timedRead B h (pairLayout s) (c ∘ p.symm) K (v,i)‖^2)
  rw [t]
  have w (f : Fin 2 → Bool) : f=![f 0,f 1] := by funext i; fin_cases i <;> rfl
  rw [w (c ∘ p.symm)]
  exact ordered_read_le _ _ _ _ _ _

end
end SlabHeat3D
