import SlabHeat3D.PhysicalGramExpansion
import SlabHeat3D.SlotResidualEstimate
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

/-- A first-order position expansion with a quadratic remainder suffices
for the full downward contribution. No mixed static premise remains. -/
theorem physical_position_residual (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤C)
    (p₀ : ∀ k≤d+3,PositionExpansionBound hν hg he U A k (C*ε^2))
    (small : (C*ε+3*pairPrice ν d)*ε≤1/2) (c : SlotArray J (d+4)) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (w-(O U c).val-ε • (O U (slotRaise A b)).val) ^ 2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
        2*(C*ε+3*pairPrice ν (d+2))*raiseCost ν (d+1)*ε^2*slotSize V b)^2+
      volumeNorm V (π₁ (d+2) w-(O U c).val) ^ 2 := by
  exact physical_residual_estimate hν hg he hs hn hb hp e (by unfold pairPrice; positivity)
    small (physical_gram_first_order hν hg he hs hc (fun k hk => p₀ k (by omega)))
    (physical_gram_first_order hν hg he hs hc p₀) c

/-- For (176) alone an O(ε) comparison on the position blocks suffices. -/
theorem physical_position_descent (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤C)
    (p₀ : ∀ k≤d+3,PositionGramBound hν hg he U k (C*ε))
    (small : C*ε≤1/2) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w)≤2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
      2*C*raiseCost ν (d+1)*ε^2*slotSize V b := by
  have l := full_gram_of_positions (d:=d) hν hg he (mul_nonneg hc he)
    (fun k hk => p₀ k (by omega))
  have u := full_gram_of_positions (d:=d+2) hν hg he (mul_nonneg hc he) p₀
  exact physical_downward_size hν hg he hs hn hb hp e hc
    (fun _ ha => (slot_gram_comparison hν hg he l small ha).1)
    (fun a _ => u _ b (slot_raise_symmetric A a) hb)


end
end SlabHeat3D
