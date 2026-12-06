import SlabHeat3D.SinglePositionSector
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M
local notation "Y" => gradeValue hν hg he
local notation "F" => gramDefect hν hg he



variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹


theorem single_position_gram (a b : SlotArray J (d+1)) (hb : SlotSymmetric b)
    (pb : AtMostOnePosition b) :
    |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b|≤
      linearGramCost ν ε*ε^2*slotSize V a*slotSize V b := by
  rw [←gram_metric_all_degrees]
  apply single_position_metric_bound (gram_momentum_compatible hν hg he U) slab_volume_pos
    (mul_nonneg (linear_gram_cost_nonneg hν hs) (sq_nonneg ε)) _ a b hb pb
  intro x y hx hy _ _
  rw [gram_metric_all_degrees]
  exact physical_linear_gram hν hg he hs x y hx hy

theorem single_position_expansion (R : Matrix I I ℝ) (a b : SlotArray J (d+1))
    (hb : SlotSymmetric b) (pb : AtMostOnePosition b) :
    |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction R b)|≤
      linearGramCost ν ε*ε^2*slotSize V a*slotSize V b := by
  rw [←corrected_metric]
  apply single_position_metric_bound (corrected_compatible hν hg he U R) slab_volume_pos
    (mul_nonneg (linear_gram_cost_nonneg hν hs) (sq_nonneg ε)) _ a b hb pb
  intro x y hx hy _ _
  rw [corrected_metric,pair_action_linear_degree]
  simpa [slotMetric,slotPair] using physical_linear_gram hν hg he hs x y hx hy

theorem higher_trial_residual (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : linearGramCost ν ε≤C)
    (bounds : ∀ k,0<k → k≤d+3 → PositionTrialBounds ν g ε U A k (3*ε) (C*ε^2))
    (small : (C*ε+3*pairPrice ν d)*ε≤1/2) (c : SlotArray J (d+4)) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (w-(O U c).val-ε • (O U (slotRaise A b)).val) ^ 2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
        2*(C*ε+3*pairPrice ν (d+2))*raiseCost ν (d+1)*ε^2*slotSize V b)^2+
      volumeNorm V (π₁ (d+2) w-(O U c).val) ^ 2 :=
  trial_residual_estimate hν hg he hs hn hb hp e ((linear_gram_cost_nonneg hν hs).trans hc)
    (higher_position_trials hν hg he hs A _ (mul_le_mul_of_nonneg_right hc (sq_nonneg ε)) bounds)
    small c


end
end SlabHeat3D
