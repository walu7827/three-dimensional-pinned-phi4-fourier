import SlabHeat3D.InheritedRead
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


/-- Selecting one momentum coordinate at every site only restricts
the remaining sum. Both the selected site and the reading site survive. -/
theorem inherited_mass {t : ℝ} (ht : 0≤t) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    (∑ i,∑ j,cMass (inheritedTail U t h e c K i j))≤
      cMass (timedRead U (t+h) (skipMark e) c K) := by
  let f := timedRead U (t+h) (skipMark e) c K
  calc
    _ ≤ ∑ i : I,∑ j : I,∑ v,‖f (slotCons (.inr i) v,j)‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        propagate_contract hν hg he hs ht (fun v => f (slotCons (.inr i) v,j))
    _ ≤ ∑ x : J,∑ j : I,∑ v,‖f (slotCons x v,j)‖^2 := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (by positivity)
    _ = cMass f := by
      rw [cMass,Fintype.sum_prod_type,sum_slot_head]
      exact sum_congr rfl fun _ _ => sum_comm

theorem inherited_normalized {t : ℝ} (ht : 0≤t) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    Real.sqrt ((∑ i,∑ j,cMass (inheritedTail U t h e c K i j))/V)≤
      pairAtTime U (t+h) K := by
  rw [Real.sqrt_div (show 0≤∑ i,∑ j,cMass (inheritedTail U t h e c K i j) from
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => c_mass_nonneg _)]
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (inherited_mass hν hg he hs ht h e c K))
    (Real.sqrt_nonneg _)).trans (timed_read_le _ _ _ _ _)

/-- The previous layer is used only inside its original remaining
time. There is no loss in volume, degree, or the number of sites. -/
theorem inherited_window {R D H t h : ℝ} (ht : 0≤t) (tr : t≤R) (hp : 0≤h) (hr : h≤D-R)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1))
    (prev : ∀ u ∈ Set.Icc (0:ℝ) D,pairAtTime U u K≤H) :
    (∑ i,∑ j,cMass (inheritedTail U t h e c K i j))/V≤H^2 := by
  have a := (inherited_normalized hν hg he hs ht h e c K).trans
    (prev (t+h) ⟨add_nonneg ht hp,by linarith⟩)
  exact (Real.sqrt_le_iff.mp a).2

end
end SlabHeat3D
