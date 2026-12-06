import SlabHeat3D.SlotStrongReturn
import SlabHeat3D.SlotResidual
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

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹
local notation "R" => raiseCost ν (d+1)

theorem physical_adjoint_size {b : SlotArray J (d+4)} (hb : SlotSymmetric b) :
    slotSize V (slotAdjoint A b)≤R*slotSize V b := by
  let a := slotAdjoint A b
  have ha := slot_adjoint_symmetric A b
  have s : 0≤slotSize V b := Real.sqrt_nonneg _
  have r : 0≤R := Real.sqrt_nonneg _
  by_cases z : slotSize V a≤0
  · exact z.trans (by positivity)
  apply le_of_mul_le_mul_left _ (lt_of_not_ge z)
  calc
    slotSize V a*slotSize V a=slotMetric V a a := by rw [←sq,slot_size_sq slab_volume_pos]
    _ = slotMetric V (slotRaise A a) b := (slot_metric_adjoint A V ha hb).symm
    _ ≤ slotSize V (slotRaise A a)*slotSize V b :=
      (le_abs_self _).trans (slot_metric_abs slab_volume_pos _ _)
    _ ≤ R*slotSize V a*slotSize V b :=
      mul_le_mul_of_nonneg_right (physical_raise_size hν hg he hs a) s
    _ = _ := by ring

theorem physical_adjoint_second_order (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C D : ℝ} (hc : 0≤C) (hd : 0≤D) (small : D*ε≤1/2)
    (low : SlotGramBound hν hg he U d (D*ε)) (high : SlotGramBound hν hg he U (d+2) (C*ε)) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w+ε • (O U (slotAdjoint A b)).val)≤
      2*(C+D)*R*ε^2*slotSize V b := by
  have r := physical_adjoint_discrepancy hν hg he hs hn hb hp e (mul_nonneg hd he) small
    (mul_nonneg hc he) low high
  have t := mul_le_mul_of_nonneg_left (physical_adjoint_size hν hg he hs hb) (mul_nonneg hd he)
  exact r.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left t (C*ε*R*slotSize V b)) he) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

/-- R20 (176) with the true same-degree term still visible. -/
theorem physical_residual_estimate (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C D : ℝ} (hc : 0≤C) (small : D≤1/2)
    (low : SlotGramBound hν hg he U d D) (high : SlotGramBound hν hg he U (d+2) (C*ε))
    (c : SlotArray J (d+4)) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (w-(O U c).val-ε • (O U (slotRaise A b)).val) ^ 2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+2*C*R*ε^2*slotSize V b)^2+
      volumeNorm V (π₁ (d+2) w-(O U c).val) ^ 2 := by
  intro w
  have l := physical_downward_size hν hg he hs hn hb hp e hc
    (fun _ ha => (slot_gram_comparison hν hg he low small ha).1)
    (fun a _ => high _ b (slot_raise_symmetric A a) hb)
  have t := slot_residual_square hν hg he hn U A
    (physical_energy_root_inverse hν hg he hs).1 b c hp e
  change ‖w-_ - _‖^2=‖π₁ d w‖^2+‖π₁ (d+2) w-(O U c).val‖^2 at t
  rw [volume_norm_sq slab_volume_pos,t,add_div,←volume_norm_sq slab_volume_pos,←volume_norm_sq slab_volume_pos]
  exact add_le_add_left (pow_le_pow_left₀ (by unfold volumeNorm; positivity) l 2) _


end
end SlabHeat3D
