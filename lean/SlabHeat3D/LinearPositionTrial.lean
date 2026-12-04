import SlabHeat3D.OnePositionSlot
import SlabHeat3D.LinearPositionBound
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Y" => gradeValue hν hg he

theorem linear_position_trial (A : Matrix I I ℝ) (κ : ℝ) {η : ℝ}
    (hη : linearGramCost ν ε*ε^2≤η) : PositionTrialBounds ν g ε U A 0 κ η := by
  intro a _ pa
  let y := onePositionVector a
  have e : (∫ q,(positionTop U a q)^2 ∂slabPositions n M ν g ε)=
      ∫ x : Ph,(y ⬝ᵥ (U *ᵥ x.1))^2 ∂G := by
    simp_rw [one_position_top]
    exact (position_expectation hν hg he (f:=fun q => (y ⬝ᵥ (U *ᵥ q))^2)
      (by unfold mulVec dotProduct; fun_prop)).symm
  have h := (physical_linear_position hν hg he hs y).trans
    (mul_le_mul_of_nonneg_right hη (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have t : |(∫ q,(positionTop U a q)^2 ∂slabPositions n M ν g ε)/V-
      positionTarget A κ a|≤η*slotMetric V a a := by
    rw [e,one_position_target,one_position_metric a pa,←sub_div,abs_div,
      abs_of_pos slab_volume_pos,←mul_div_assoc]
    exact div_le_div_of_nonneg_right h slab_volume_pos.le
  obtain ⟨l,r⟩ := abs_le.mp t
  refine ⟨fun f hf => ?_,positionTop U a,rfl,by linarith only [r]⟩
  rw [show f=positionTop U a from hf]
  linarith only [l]

/-- Includes arbitrary position-momentum cross terms, in the actual
projected Hilbert metric with the original factorial and volume. -/
theorem physical_linear_gram (a b : SlotArray J (0+1)) (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    |⟪Y U 0 a,Y U 0 b⟫_ℝ/V-slotMetric V a b|≤
      linearGramCost ν ε*ε^2*slotSize V a*slotSize V b := by
  have h := linear_position_trial hν hg he hs (n:=n) (M:=M) 0 0 le_rfl
  apply (full_gram_iff_trials (d:=0) hν hg he U 0
    (mul_nonneg (linear_gram_cost_nonneg hν hs) (sq_nonneg ε))).mp _ 0 le_rfl a b ha hb
  intro k hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact h

theorem higher_position_trials {d : ℕ} (A : Matrix I I ℝ) (κ : ℝ) {η : ℝ}
    (hη : linearGramCost ν ε*ε^2≤η)
    (h : ∀ k,0<k → k≤d → PositionTrialBounds ν g ε U A k κ η) :
    ∀ k≤d,PositionTrialBounds ν g ε U A k κ η := by
  intro k hk
  cases k with
  | zero => exact linear_position_trial hν hg he hs A κ hη
  | succ k => exact h _ (Nat.succ_pos _) hk

theorem higher_expansion_iff_trials {d : ℕ} (A : Matrix I I ℝ) {η : ℝ}
    (hη : linearGramCost ν ε*ε^2≤η) :
    (∀ k,0<k → k≤d → PositionTrialBounds ν g ε U A k (3*ε) η) ↔
    ∀ k≤d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b)|≤
        η*slotSize V a*slotSize V b := by
  rw [←full_expansion_iff_trials hν hg he U A
    ((mul_nonneg (linear_gram_cost_nonneg hν hs) (sq_nonneg ε)).trans hη)]
  exact ⟨higher_position_trials hν hg he hs A _ hη,fun h k _ hk => h k hk⟩


end
end SlabHeat3D
