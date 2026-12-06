import SlabHeat3D.BareJointTest
import SlabHeat3D.BareForceParts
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

theorem bare_force_flip (hν : 0<ν) (f : PacketPoint → ℂ) (X : ℝ) (z : Z) :
    bareForce ν f X (bareSample ν (bareJoint z))= -bareForce ν f X (bareSample ν z) := by
  have c (v : Z) : energyChart U (bareSample ν v)=v.ofLp :=
    chart_decode_energy _ _ (bare_inverse_id hν).2.1 _
  have d (i : I) (x : Ph) : fderiv ℝ (bareQuadratic ν f X) x (momentumDirection i)=
      ∑ b,bareBranchBoard f X (.inr i) b*(energyChart U x b:ℂ) :=
    force_momentum_row U (bare_branch_symmetric f X) i x
  simp only [bareForce,hartreePerturbation,d,c]
  rw [←Equiv.sum_comp (Equiv.neg I),←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Equiv.neg_apply,(bare_sample_flip hν z _).1,neg_neg,bare_variance_flip hν,
    ←Equiv.sum_comp (bareFlip (n:=n) (M:=M)),←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  change bareBranchBoard f X (bareFlip (.inr i)) (bareFlip b)*(bareJoint z (bareFlip b):ℂ)=_
  rw [bare_branch_flip,bare_joint_entry,show bareParity (.inr i : J)= -1 from rfl]
  push_cast
  linear_combination -(bareBranchBoard f X (.inr i) b*(z b:ℂ))*bare_parity_square b

/-- R9 after (78). The combined inversion leaves Q_h and D₄ fixed
and reverses W_f, even for a test that is not even in wave number. -/
theorem bare_endpoint_zero (hν : 0<ν) (h f : PacketPoint → ℂ) (X : ℝ) :
    bareEndpointPair ν h f X 0 n M=0 := by
  let G := bareEndpoint (n:=n) (M:=M) ν h f X 0
  have c : Continuous G := (bare_endpoint_growth ν h f X 0).1.continuous
  have v : (G ∘ bareSample ν) ∘ bareJoint=fun z : Z => -G (bareSample ν z) := by
    funext z
    simp only [Function.comp_apply,G,bareEndpoint,bare_state_zero,bare_quartic_flip hν,
      bare_quadratic_flip hν,bare_force_flip hν,mul_neg]
  have a := (bare_joint_law (n:=n) (M:=M)).hasLaw.integral_comp
    (c.comp (bare_sample_cont ν)).aestronglyMeasurable
  rw [v,integral_neg] at a
  have b := (bare_sample_map ν).hasLaw.integral_comp c.aestronglyMeasurable
  rw [bareEndpointPair,←b]
  exact (congrArg (· /(slabVolume n M:ℂ)) (neg_eq_self.mp a)).trans (zero_div _)

end
end SlabHeat3D
