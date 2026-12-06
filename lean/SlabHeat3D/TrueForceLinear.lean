import SlabHeat3D.TrueForceVariance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e
local notation "R" => (Ph →L[ℝ] ℝ)
local notation "C₀" => forceVarianceCost ν

theorem force_odd_zero {f : Ph → ℝ} (h : TG f) (a : ∀ x,f (-x)= -f x) (ν e : ℝ) :
    (∫ x,f x ∂gibbs n M ν 1 e)=0 := by
  have q := (physical_gibbs_global_sign (n:=n) (M:=M) ν 1 e).hasLaw.integral_comp
    h.1.continuous.aestronglyMeasurable
  change (∫ x,f (-x) ∂gibbs n M ν 1 e)=_ at q
  simp_rw [a,integral_neg] at q
  linarith

def forceRowFourth (ν K : ℝ) := 5*(forceVarianceCost ν*K)^2

include p he s

/-- R8 §2, the doubling step actually needed in the Hessian.
K bounds the squared length of the physical row. -/
theorem true_force_linear (b : R) {K : ℝ} (k : (∑ a : J,b (forceAxis a)^2)≤K) :
    (∫ x,b x^4 ∂G)≤forceRowFourth ν K := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one he
  have c : 0≤C₀ := by unfold forceVarianceCost; positivity
  have v := true_force_variance p he s b.hasTemperateGrowth
  rw [force_odd_zero b.hasTemperateGrowth (fun x => map_neg b x),zero_pow (by decide : 2≠0),
    sub_zero] at v
  have db (x : Ph) : fderiv ℝ b x=b := b.hasFDerivAt.fderiv
  simp only [db,integral_const,probReal_univ,one_smul] at v
  have w := v.trans (mul_le_mul_of_nonneg_left k c)
  have u : 0≤∫ x,b x^2 ∂G := by positivity
  have t := true_force_variance p he s (b.hasTemperateGrowth.pow 2)
  have eq (a : J) (x : Ph) :
      (fderiv ℝ (fun y => b y^2) x (forceAxis a))^2=
        4*b (forceAxis a)^2*b x^2 := by
    rw [fderiv_fun_pow 2 b.differentiableAt,db,ContinuousLinearMap.smul_apply,smul_eq_mul]
    norm_num
    ring
  change (∫ x,(b x^2)^2 ∂G)-(∫ x,b x^2 ∂G)^2≤C₀*∑ j : J,∫ x,
    (fderiv ℝ (fun y => b y^2) x (forceAxis j))^2 ∂G at t
  simp only [eq,integral_const_mul,←pow_mul] at t
  rw [←sum_mul,←mul_sum] at t
  have y := mul_le_mul w w u (u.trans w)
  have z := mul_le_mul (mul_le_mul_of_nonneg_left k c) w u (u.trans w)
  unfold forceRowFourth
  norm_num only [Nat.reduceMul] at t
  nlinarith only [t,y,z]

end
end SlabHeat3D
