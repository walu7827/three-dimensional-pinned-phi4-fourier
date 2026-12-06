import SlabHeat3D.PositionTrialBounds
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



theorem full_gram_iff_trials (U A : Matrix I I ℝ) {δ : ℝ} (hd : 0≤δ) :
    (∀ k≤d,PositionTrialBounds ν g ε U A k 0 δ) ↔
    ∀ k≤d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b|≤δ*slotSize V a*slotSize V b := by
  constructor
  · intro h k hk a b _ hb
    rw [←gram_metric_all_degrees]
    exact compatible_pair_bound (gram_momentum_compatible hν hg he U) slab_volume_pos hd
      (fun l hl => position_gram_pair hν hg he ((position_trials_gram hν hg he U A hd).mp
        (h l (hl.trans hk)))) a b hb
  · intro h k hk
    exact (position_trials_gram hν hg he U A hd).mpr (fun a b ha hb _ _ => h k hk a b ha hb)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹

theorem trial_downward_size (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤C)
    (bounds : ∀ k≤d+3,PositionTrialBounds ν g ε U A k 0 (C*ε)) (small : C*ε≤1/2) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w)≤2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
      2*C*raiseCost ν (d+1)*ε^2*slotSize V b :=
  physical_position_descent hν hg he hs hn hb hp e hc
    (fun k hk => (position_trials_gram hν hg he U A (mul_nonneg hc he)).mp (bounds k hk)) small

theorem trial_residual_estimate (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤C)
    (bounds : ∀ k≤d+3,PositionTrialBounds ν g ε U A k (3*ε) (C*ε^2))
    (small : (C*ε+3*pairPrice ν d)*ε≤1/2) (c : SlotArray J (d+4)) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (w-(O U c).val-ε • (O U (slotRaise A b)).val) ^ 2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
        2*(C*ε+3*pairPrice ν (d+2))*raiseCost ν (d+1)*ε^2*slotSize V b)^2+
      volumeNorm V (π₁ (d+2) w-(O U c).val) ^ 2 :=
  physical_position_residual hν hg he hs hn hb hp e hc
    (fun k hk => (position_trials_expansion hν hg he U A (by positivity)).mp (bounds k hk)) small c


end
end SlabHeat3D
