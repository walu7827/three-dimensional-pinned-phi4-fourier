import SlabHeat3D.PositionLawGram
import SlabHeat3D.PositionResidual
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

/-- The unnormalized Euclidean pair term, after summing unordered legs. -/
def positionPairTerm (A : Matrix I I ℝ) :
    (k : ℕ) → SlotArray J (k+1) → SlotArray J (k+1) → ℝ
  | 0,_,_ => 0
  | k+1,a,b => (((k:ℝ)+2)*((k:ℝ)+1)/2)*(∑ t,∑ i,pairRead A a t i*pairRead A b t i)

theorem position_pair_term_eq (A : Matrix I I ℝ) {a b : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    positionPairTerm A d a b=slotPair a (pairAction A b) := by
  cases d with
  | zero => simp [positionPairTerm,pair_action_linear_degree,slotPair]
  | succ k => exact (pair_action_form A ha hb).symm

/-- A position-law estimate only. No phase-space projection, momentum
tests or unspecified choice of lower corrections occurs here. -/
def PositionLawBound (ν g ε : ℝ) (U A : Matrix I I ℝ) (k : ℕ) (κ η : ℝ) : Prop :=
  ∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b → PositionOnly a → PositionOnly b →
    ∀ f r,PositionNormal ν g ε U k a f → PositionNormal ν g ε U k b r →
      |(∫ q,f q*r q ∂slabPositions n M ν g ε)/V-slotMetric V a b+
        κ*(((k+1).factorial:ℝ)*positionPairTerm A k a b/V)|≤η*slotSize V a*slotSize V b

theorem position_law_iff (U A : Matrix I I ℝ) (κ η : ℝ) :
    PositionLawBound ν g ε U A d κ η ↔
      ∀ a b : SlotArray J (d+1),SlotSymmetric a → SlotSymmetric b → PositionOnly a → PositionOnly b →
        |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b+κ*slotMetric V a (pairAction A b)|≤
          η*slotSize V a*slotSize V b := by
  constructor
  · intro h a b ha hb pa pb
    obtain ⟨f,p,_⟩ := position_normal_exists hν hg he U ha pa
    obtain ⟨r,s,_⟩ := position_normal_exists hν hg he U hb pb
    have t := h a b ha hb pa pb f r p s
    rw [←position_law_gram hν hg he U ha hb pa pb p s,position_pair_term_eq A ha hb] at t
    exact t
  · intro h a b ha hb pa pb f r p s
    rw [←position_law_gram hν hg he U ha hb pa pb p s,position_pair_term_eq A ha hb]
    exact h a b ha hb pa pb

theorem position_law_gram_iff (U A : Matrix I I ℝ) (δ : ℝ) :
    PositionLawBound ν g ε U A d 0 δ ↔ PositionGramBound hν hg he U d δ := by
  rw [position_law_iff hν hg he]
  simp only [zero_mul,add_zero,PositionGramBound]

theorem position_law_expansion_iff (U A : Matrix I I ℝ) (η : ℝ) :
    PositionLawBound ν g ε U A d (3*ε) η ↔ PositionExpansionBound hν hg he U A d η :=
  position_law_iff hν hg he U A _ _


end
end SlabHeat3D
