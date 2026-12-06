import SlabHeat3D.FreshCoordinates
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


theorem complete_two_marks (g : Fin 2 ↪ Fin k) :
    ∃ e : MarkLayout k (k-2),∀ i,e (.inl i)=g i := by
  let s : LegPair k := ⟨univ.map g,mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩
  have mem (i : Fin 2) : g i ∈ s.val := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let p := fun i => (s.val.orderIsoOfFin (leg_pair_card s)).symm ⟨g i,mem i⟩
  have eq (i) : pairLayout s (.inl (p i))=g i := by
    change ((s.val.orderIsoOfFin (leg_pair_card s)) (p i)).val=_
    simp [p]
  have inj : Function.Injective p := by
    intro i j h
    apply g.injective
    rw [←eq,←eq,h]
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  exact ⟨(Equiv.sumCongr q (Equiv.refl _)).trans (pairLayout s),eq⟩

theorem same_marks_length (B : Mat) (h : ℝ) (K : ComplexSlots J k)
    (e : MarkLayout k d) (f : MarkLayout k l) (a : ∀ i,e (.inl i)=f (.inl i))
    (c : Fin 2 → Bool) :
    cLength (timedRead B h e c K)=cLength (timedRead B h f c K) := by
  have card := (Fintype.card_congr e).trans (Fintype.card_congr f).symm
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have eq : l=d := by omega
  subst l
  have p (i : Fin d) : ∃ j : Fin d,f (.inr j)=e (.inr i) := by
    obtain ⟨u,hu⟩ := f.surjective (e (.inr i))
    cases u with
    | inl j => rw [←a] at hu; exact False.elim (Sum.inl_ne_inr (e.injective hu))
    | inr j => exact ⟨j,hu⟩
  choose q hq using p
  have inj : Function.Injective q := by
    intro i j eq
    apply Sum.inr.inj
    apply e.injective
    rw [←hq,←hq,eq]
  let Q := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
  have w : (Equiv.sumCongr (Equiv.refl _) Q).trans f=e := by
    apply Equiv.ext; intro i
    cases i with
    | inl j => exact (a j).symm
    | inr j => exact hq j
  unfold cLength cMass
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,←w]
  simp_rw [timed_read_reorder]
  exact (slotPerm Q.symm).sum_comp (fun v => ∑ i,‖timedRead B h f c K (v,i)‖^2)

/-- If no mark is among the three new positions, drop exactly those
three coordinates. The order of the remaining free labels is immaterial. -/
theorem match_old_layout (e : MarkLayout (k+3) (k+1)) (old : ¬touchesNew e) :
    ∃ f : MarkLayout k (k-2),∀ i,e (.inl i)=skipMark (skipMark (skipMark f)) (.inl i) := by
  have h (i : Fin 2) : 3 ≤ (e (.inl i)).val := le_of_not_gt (fun p => old ⟨i,p⟩)
  let g := fun i : Fin 2 => (⟨(e (.inl i)).val-3,by have := h i; omega⟩ : Fin k)
  have eq (i) : e (.inl i)=(g i).succ.succ.succ := by
    apply Fin.ext; simp [g]; have := h i; omega
  have inj : Function.Injective g := by
    intro i j a
    apply Sum.inl.inj
    apply e.injective
    rw [eq,eq j,a]
  obtain ⟨f,hf⟩ := complete_two_marks ⟨g,inj⟩
  refine ⟨f,fun i => ?_⟩
  change e (.inl i)=(f (.inl i)).succ.succ.succ
  rw [hf]; exact eq i

end
end SlabHeat3D
