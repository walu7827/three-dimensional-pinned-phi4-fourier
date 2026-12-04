import SlabHeat3D.MomentumGrade
import SlabHeat3D.MomentumHead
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

theorem momentum_head_pair (U : Matrix I I ℝ) (i : I) (a : SlotArray J (d+1))
    {b : SlotArray J (d+2)} {f : Ph → ℝ} (hf : Pol (d+2) f) (e : v hf.temperate=(O U b).val) :
    ⟪(O U (momentumHead i a)).val,(O U b).val⟫_ℝ=
      ⟪v (energy_slots_degree U a).temperate,v (hf.derivative (momentumDirection i)).temperate⟫_ℝ := by
  have p := energy_slots_degree U a
  have r := momentum_creation_degree i p
  have t : Pol d (fun x => energySlots U (momentumHead i a) x-
      (energySlots U a x*x.2 i-momentumD i (energySlots U a) x)) := by
    simp_rw [momentum_head_energy,sub_sub_cancel]
    exact p.derivative _
  have w := slot_projection_of_remainder hν hg he U _ r.temperate t
  rw [←w,grade_left_pair hν hg he (O U b).property,←e,real_trial_inner,real_trial_inner]
  exact (momentum_grade_parts hν hg he i p.temperate hf.temperate).symm


end
end SlabHeat3D
