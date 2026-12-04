import SlabHeat3D.PairAction
import SlabHeat3D.PositionGram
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

/-- R20 (174) predicts M - I = -3 ε times the unordered pair sum.
Hence the remainder to be estimated has a plus sign. -/
def correctedDefect (U A : Matrix I I ℝ) (k : ℕ) (b : SlotArray J (k+1)) (t : Fin (k+1) → J) :=
  F U k b t+3*ε*pairAction A b t

local notation "T" => correctedDefect hν hg he

theorem corrected_compatible (U A : Matrix I I ℝ) : MomentumCompatible (T U A) where
  symm _ _ hb p t := by
    rw [correctedDefect,correctedDefect,gram_column_symmetric hν hg he U hb p,pair_action_symmetric A hb p]
  exchange k a b _ _ := by
    have e (a b : SlotArray J (k+1)) : slotPair a (T U A k b)=
        slotPair a (F U k b)+3*ε*slotPair a (pairAction A b) := by
      simp only [slotPair,correctedDefect,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e,e,gram_column_exchange hν hg he U a b,pair_action_exchange A a b]
  zero k := by funext t; simp [correctedDefect,gram_column_zero,pairAction]
  base a _ i t := by
    rw [correctedDefect,gram_slice_base,pair_action_linear_degree,Pi.zero_apply,mul_zero,add_zero]
  step k a ha i t := by
    rw [correctedDefect,correctedDefect,gram_slice_step hν hg he U ha,pair_action_slice]
    rfl

theorem corrected_metric (U A : Matrix I I ℝ) (a b : SlotArray J (d+1)) :
    slotMetric V a (T U A d b)=
      ⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b) := by
  rw [←gram_metric_all_degrees]
  have w : slotPair a (T U A d b)=slotPair a (F U d b)+3*ε*slotPair a (pairAction A b) := by
    simp only [slotPair,correctedDefect,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [slotMetric,w,slotMetric,slotMetric]
  ring

def PositionExpansionBound (U A : Matrix I I ℝ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ a b : SlotArray J (k+1), SlotSymmetric a → SlotSymmetric b → PositionOnly a → PositionOnly b →
    |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b)|≤
      η*slotSize V a*slotSize V b

theorem full_expansion_of_positions {U A : Matrix I I ℝ} {η : ℝ} (he' : 0≤η)
    (p : ∀ k≤d,PositionExpansionBound hν hg he U A k η)
    (a b : SlotArray J (d+1)) (hb : SlotSymmetric b) :
    |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b)|≤
      η*slotSize V a*slotSize V b := by
  rw [←corrected_metric]
  refine compatible_pair_bound (corrected_compatible hν hg he U A) slab_volume_pos he' ?_ a b hb
  intro k hk x y hx hy px py
  rw [corrected_metric]
  exact p k hk x y hx hy px py


end
end SlabHeat3D
