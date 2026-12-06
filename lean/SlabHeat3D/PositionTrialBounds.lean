import SlabHeat3D.PositionMinimum
import SlabHeat3D.PositionDiagonal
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
local notation "Conf" => Field n M
local notation "CP" => ParityPolynomial (Field n M)
local notation "μq" => slabPositions n M ν g ε

/-- Lower control for every correction and one trial for the upper
control. Both use only the original position density. -/
def PositionTrialBounds (ν g ε : ℝ) (U A : Matrix I I ℝ) (k : ℕ) (κ η : ℝ) : Prop :=
  ∀ a : SlotArray J (k+1),SlotSymmetric a → PositionOnly a →
    (∀ r,FitsPositionTop U k a r →
      positionTarget A κ a-η*slotMetric V a a≤(∫ q,(r q)^2 ∂slabPositions n M ν g ε)/V) ∧
    (∃ r,FitsPositionTop U k a r ∧
      (∫ q,(r q)^2 ∂slabPositions n M ν g ε)/V≤positionTarget A κ a+η*slotMetric V a a)

include hν hg he in
theorem position_trials_iff (U A : Matrix I I ℝ) (κ η : ℝ) :
    PositionTrialBounds ν g ε U A d κ η ↔ PositionDiagonalBound ν g ε U A d κ η := by
  constructor
  · intro h a ha pa f p
    obtain ⟨l,r,t,u⟩ := h a ha pa
    have lower := l f (normal_fits_top p)
    have w := ((position_trial_minimum hν hg he p).2 ⟨r,t,rfl⟩).trans u
    exact abs_le.mpr ⟨by linarith only [lower],by linarith only [w]⟩
  · intro h a ha pa
    obtain ⟨f,p,_⟩ := position_normal_exists hν hg he U ha pa
    obtain ⟨l,u⟩ := abs_le.mp (h a ha pa f p)
    refine ⟨fun r t => ?_,f,normal_fits_top p,by linarith only [u]⟩
    have w := (position_trial_minimum hν hg he p).2 ⟨r,t,rfl⟩
    exact le_trans (by linarith only [l]) w

theorem position_trials_gram (U A : Matrix I I ℝ) {η : ℝ} (hη : 0≤η) :
    PositionTrialBounds ν g ε U A d 0 η ↔ PositionGramBound hν hg he U d η :=
  (position_trials_iff hν hg he U A 0 η).trans
    ((position_diagonal_iff hν hg he U A 0 hη).trans (position_law_gram_iff hν hg he U A η))

theorem position_trials_expansion (U A : Matrix I I ℝ) {η : ℝ} (hη : 0≤η) :
    PositionTrialBounds ν g ε U A d (3*ε) η ↔ PositionExpansionBound hν hg he U A d η :=
  (position_trials_iff hν hg he U A (3*ε) η).trans
    ((position_diagonal_iff hν hg he U A (3*ε) hη).trans (position_law_expansion_iff hν hg he U A η))

/-- Simultaneously through any finite degree, the very same remainder
constant is necessary and sufficient. Degree one is included. -/
theorem full_expansion_iff_trials (U A : Matrix I I ℝ) {η : ℝ} (hη : 0≤η) :
    (∀ k≤d,PositionTrialBounds ν g ε U A k (3*ε) η) ↔
    ∀ k≤d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b)|≤
        η*slotSize V a*slotSize V b := by
  constructor
  · intro h k hk a b _ hb
    exact full_expansion_of_positions hν hg he hη
      (fun l hl => (position_trials_expansion hν hg he U A hη).mp (h l (hl.trans hk))) a b hb
  · intro h k hk
    exact (position_trials_expansion hν hg he U A hη).mpr (fun a b ha hb _ _ => h k hk a b ha hb)


end
end SlabHeat3D
