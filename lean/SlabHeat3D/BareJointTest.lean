import SlabHeat3D.BareJointInversion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

theorem bare_branch_flip (f : PacketPoint → ℂ) (X : ℝ) (a b : J) :
    bareBranchBoard f X (bareFlip a) (bareFlip b)=
      (bareParity a:ℂ)*bareParity b*bareBranchBoard f X a b := by
  have e (z : PacketPoint) :
      branchMatrix f (reverseWave z) (packetMomentum a) (packetMomentum b)=
        (bareParity a:ℂ)*bareParity b*branchMatrix f z (packetMomentum a) (packetMomentum b) := by
    cases a <;> cases b <;>
      simp [branchMatrix,polarSymbol,energyPolar,branchAmplitude,reverseWave,bareParity,packetMomentum] <;> ring
  rw [bareBranchBoard,bareBranchBoard,←Equiv.sum_comp (Equiv.neg (SlabGrid n M)),
    ←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Equiv.neg_apply,bare_grid_reverse,bare_char_reverse,(bare_flip_site a).1,
    (bare_flip_site b).1,(bare_flip_site a).2.1,(bare_flip_site b).2.1,e,
    show -(-(-packetSite a)+ -packetSite b)= -packetSite a+packetSite b by abel]
  ring

omit [NeZero M] in
theorem bare_joint_entry (z : Z) (a : J) :
    bareJoint z (bareFlip a)=bareParity a*z a := by
  have e : bareFlip (bareFlip a)=a := by cases a <;> simp [bareFlip]
  change bareParity (bareFlip a)*z (bareFlip (bareFlip a))=_
  rw [e,(bare_flip_site a).2.2.1]

omit [NeZero M] in
theorem bare_parity_square (a : J) : (bareParity a:ℂ)^2=1 := by
  exact_mod_cast (show bareParity a^2=1 by rw [sq,(bare_flip_site a).2.2.2])

theorem bare_quadratic_flip (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (z : Z) :
    bareQuadratic ν f X (bareSample ν (bareJoint z))=bareQuadratic ν f X (bareSample ν z) := by
  simp only [bareQuadratic,bareSample,chart_decode_energy _ _ (bare_inverse_id hν).2.1,wickTwo]
  rw [←Equiv.sum_comp (bareFlip (n:=n) (M:=M))]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [←Equiv.sum_comp (bareFlip (n:=n) (M:=M))]
  apply sum_congr rfl
  intro b _
  rw [bare_branch_flip,bare_joint_entry,bare_joint_entry]
  simp only [Equiv.apply_eq_iff_eq]
  push_cast
  split
  · subst b
    linear_combination
      (bareBranchBoard f X a a*((z a:ℂ)*z a*((bareParity a:ℂ)^2+1)-1))*bare_parity_square a
  · linear_combination
      (bareBranchBoard f X a b*(z a:ℂ)*z b*(bareParity b:ℂ)^2)*bare_parity_square a +
      (bareBranchBoard f X a b*(z a:ℂ)*z b)*bare_parity_square b

theorem bare_quartic_flip (hν : 0<ν) (z : Z) :
    bareQuartic ν (bareSample ν (bareJoint z))=bareQuartic ν (bareSample ν z) := by
  rw [bareQuartic,bareQuartic,←Equiv.sum_comp (Equiv.neg I)]
  simp only [Equiv.neg_apply,(bare_sample_flip hν z _).1,neg_neg,bare_variance_flip hν]

end
end SlabHeat3D
