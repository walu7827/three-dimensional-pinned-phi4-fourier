import SlabHeat3D.PositionLawExpansion
import SlabHeat3D.SlotPolarization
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

def positionTarget (A : Matrix I I ℝ) (κ : ℝ) (a : SlotArray J (d+1)) :=
  slotMetric V a a-κ*(((d+1).factorial:ℝ)*positionPairTerm A d a a/V)

def PositionDiagonalBound (ν g ε : ℝ) (U A : Matrix I I ℝ) (k : ℕ) (κ η : ℝ) : Prop :=
  ∀ a : SlotArray J (k+1),SlotSymmetric a → PositionOnly a →
    ∀ f,PositionNormal ν g ε U k a f →
      |(∫ q,(f q)^2 ∂slabPositions n M ν g ε)/V-positionTarget A κ a|≤η*slotMetric V a a

include hν hg he in
theorem position_diagonal_iff (U A : Matrix I I ℝ) (κ : ℝ) {η : ℝ} (hη : 0≤η) :
    PositionDiagonalBound ν g ε U A d κ η ↔ PositionLawBound ν g ε U A d κ η := by
  constructor
  · intro p
    rw [position_law_iff hν hg he]
    let B := fun a b : SlotArray J (d+1) =>
      slotMetric V a (F U d b)+κ*slotMetric V a (pairAction A b)
    have s (a b : SlotArray J (d+1)) : B a b=B b a := by
      unfold B slotMetric
      rw [gram_column_exchange hν hg he U a b,pair_action_exchange A a b]
    have l (x y : ℝ) (a b c : SlotArray J (d+1)) : B (x • a+y • b) c=x*B a c+y*B b c := by
      unfold B
      rw [slot_metric_mix,slot_metric_mix]
      ring
    have t (a : SlotArray J (d+1)) (ha : SlotSymmetric a) (pa : PositionOnly a) :
        |B a a|≤η*slotMetric V a a := by
      obtain ⟨f,h,_⟩ := position_normal_exists hν hg he U ha pa
      have e := p a ha pa f h
      rw [positionTarget,sub_sub_eq_add_sub,position_pair_term_eq A ha ha] at e
      unfold B
      rw [gram_metric_all_degrees,position_law_gram hν hg he U ha ha pa pa h h]
      simp only [sq,slotMetric] at e ⊢
      convert e using 2; ring
    intro a b ha hb pa pb
    rw [←gram_metric_all_degrees]
    exact position_polarization slab_volume_pos hη B (fun a b _ _ => s a b) l t a b ha hb pa pb
  · intro p a ha pa f h
    have e := p a a ha ha pa pa f f h h
    rw [mul_assoc η,←sq,slot_size_sq slab_volume_pos] at e
    rw [positionTarget]
    simp only [sq]
    convert e using 2; ring


end
end SlabHeat3D
