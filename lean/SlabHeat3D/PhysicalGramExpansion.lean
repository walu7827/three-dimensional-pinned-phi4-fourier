import SlabHeat3D.CorrectedGram
import SlabHeat3D.PairMetricBound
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

theorem physical_pair_metric {a b : SlotArray J (d+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    |slotMetric V a (pairAction A b)|≤pairPrice ν d*slotSize V a*slotSize V b := by
  have r := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.2
  exact pair_metric_bound A slab_volume_pos
    (pair_read_square A (show 0≤1/ν^2 by positivity) (physical_energy_inverse_root_bound hν hg he hs)
      (fun z => by rw [r]; exact physical_energy_inverse_root_bound hν hg he hs z)) ha hb

theorem physical_gram_from_expansion {η : ℝ} (hη : 0≤η)
    (p : ∀ k≤d+1,PositionExpansionBound hν hg he U A k η) :
    SlotGramBound hν hg he U d (η+3*ε*pairPrice ν d) := by
  intro a b ha hb
  have e : |slotGramError hν hg he U a b+3*ε*slotMetric V a (pairAction A b)|≤
      η*slotSize V a*slotSize V b :=
    full_expansion_of_positions hν hg he hη p a b hb
  have h : 0≤3*ε := by positivity
  have q := mul_le_mul_of_nonneg_left (physical_pair_metric hν hg he hs ha hb) h
  rw [←abs_of_nonneg h,←abs_mul,abs_of_nonneg h] at q
  have w := (abs_sub _ _).trans (add_le_add e q)
  rw [add_sub_cancel_right] at w
  exact w.trans_eq (by ring)

theorem physical_gram_first_order {C : ℝ} (hc : 0≤C)
    (p : ∀ k≤d+1,PositionExpansionBound hν hg he U A k (C*ε^2)) :
    SlotGramBound hν hg he U d ((C*ε+3*pairPrice ν d)*ε) := by
  rw [show (C*ε+3*pairPrice ν d)*ε=C*ε^2+3*ε*pairPrice ν d by ring]
  exact physical_gram_from_expansion hν hg he hs (by positivity) p

theorem physical_variance_expansion {η : ℝ} (hη : 0≤η)
    (p : ∀ k≤d+1,PositionExpansionBound hν hg he U A k η)
    {b : SlotArray J (d+2)} (hb : SlotSymmetric b) :
    |‖(O U b).val‖^2/V-slotSize V b^2+
      3*ε*(((d+2).factorial:ℝ)*((((d:ℝ)+2)*((d:ℝ)+1)/2)*(∑ t,∑ i,(pairRead A b t i)^2))/V)|≤
      η*slotSize V b^2 := by
  have e := full_expansion_of_positions hν hg he hη p b b hb
  rw [real_inner_self_eq_norm_sq,←slot_size_sq slab_volume_pos,slotMetric,pair_action_form A hb hb,
    mul_assoc η] at e
  simpa only [sq,gradeValue] using e


end
end SlabHeat3D
