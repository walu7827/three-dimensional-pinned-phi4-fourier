import SlabHeat3D.SlotBijection
import SlabHeat3D.GibbsGreen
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

include hν hg he in
theorem momentum_grade_parts (i : I) {a f : Ph → ℝ}
    (ha : Function.HasTemperateGrowth a) (hf : Function.HasTemperateGrowth f) :
    (∫ x,a x*momentumD i f x ∂G)=∫ x,(a x*x.2 i-momentumD i a x)*f x ∂G := by
  have t := gibbs_direction_ibp hν hg he (momentumDirection i) ha hf
  change (∫ x,a x*momentumD i f x ∂G)=
    ∫ x,(a x*momentumD i (energy ν g ε) x-momentumD i a x)*f x ∂G at t
  simpa only [momentumD_energy] using t

theorem momentum_creation_degree (i : I) {a : Ph → ℝ} (ha : Pol d a) :
    Pol (d+1) (fun x => a x*x.2 i-momentumD i a x) := by
  apply (ha.mul (phase_momentum_polynomial i)).sub
  cases d with
  | zero =>
    change Pol 1 (ParityPolynomial.directional (momentumDirection i) a)
    rw [ha.derivative_zero]
    exact ParityPolynomial.zero _
  | succ k => exact (ha.derivative (momentumDirection i)).pad

theorem momentum_exact_grade (i : I) {f : Ph → ℝ} (hf : Pol (d+3) f)
    (m : v hf.temperate ∈ Q (d+1)) :
    v (hf.derivative (momentumDirection i)).temperate ∈ Q d := by
  refine ⟨real_trial_mem hν hg he (hf.derivative _), (real_trial_orthogonal hν hg he _).mpr ?_⟩
  intro a ha
  exact (momentum_grade_parts hν hg he i ha.temperate hf.temperate).trans
    ((real_trial_orthogonal hν hg he hf.temperate).mp m.2 _ (momentum_creation_degree i ha))

theorem slot_projection_of_remainder (U : Matrix I I ℝ) (a : SlotArray J (d+2))
    {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f)
    (p : Pol d (fun x => energySlots U a x-f x)) :
    π₁ d (v hf)=(O U a).val := by
  have u := energy_slots_degree U a
  have w : v u.temperate-v hf=v p.temperate := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (v u.temperate) (v hf),
      (physical_trial_L2 hν hg he u.temperate).coeFn_toLp,(physical_trial_L2 hν hg he hf).coeFn_toLp,
      (physical_trial_L2 hν hg he p.temperate).coeFn_toLp] with x l b c e
    rw [l,Pi.sub_apply]
    unfold realTrial
    rw [b,c,e]
  have k : π₁ d (v p.temperate)=0 := gibbs_next_grade_kills_lower hν hg he p
  rw [←w,map_sub] at k
  exact (sub_eq_zero.mp k).symm

theorem grade_left_pair {z : H} (m : z ∈ Q d) (x : H) :
    ⟪π₁ d x,z⟫_ℝ=⟪x,z⟫_ℝ := by
  have w := Submodule.inner_left_of_mem_orthogonal m
    (Submodule.sub_starProjection_mem_orthogonal (K:=Q d) x)
  rw [inner_sub_left] at w
  exact (sub_eq_zero.mp w).symm


end
end SlabHeat3D
