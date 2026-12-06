import SlabHeat3D.TrueForceHessian
import SlabHeat3D.TrueForceLinear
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
local notation "I" => Site n M

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e
local notation "cH" => hartreeProfile n M p zero_le_one he s
local notation "R" => (Ph →L[ℝ] ℝ)

def forceSiteCost (ν K : ℝ) :=
  18*(forceRowFourth ν 1+forceRowFourth ν K)+36*K*(forceRowFourth ν 1+(1/ν^2)^2)

def forceSiteTerm (c : Field n M) (i : I) (b : R) (x : Ph) :=
  (6*x.1 i*b x)^2+2*forceSlope c i x^2*(∑ j : J,b (forceAxis j)^2)

theorem force_site_term_growth (c : Field n M) (i : I) (b : R) : TG (forceSiteTerm c i b) :=
  ((((Function.HasTemperateGrowth.const 6).mul (phase_position_temperate i)).mul
    b.hasTemperateGrowth).pow 2).add
    (((Function.HasTemperateGrowth.const 2).mul ((force_slope_growth c i).pow 2)).mul
      (Function.HasTemperateGrowth.const _))

include p he s
private theorem position_four (i : I) :
    (∫ x,x.1 i^4 ∂G)≤forceRowFourth ν 1 := by
  have eq (x : Ph) : energyLeg 1 (.inl i) x=x.1 i := by
    change energyChart 1 x (.inl i)=_
    simp [energyChart]
  have h : (∑ a : J,energyLeg 1 (.inl i) (forceAxis a)^2)≤1 := by
    simp [eq,Fintype.sum_sum_type,forceAxis,momentumDirection,Pi.single_apply,ite_pow]
  simpa only [eq] using true_force_linear p he s _ h

theorem true_force_site (i : I) (b : R) {K : ℝ} (k : (∑ j : J,b (forceAxis j)^2)≤K) :
    (∫ x,forceSiteTerm cH i b x ∂G)≤forceSiteCost ν K := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one he
  have kp : 0≤K := (by positivity : 0≤∑ j : J,b (forceAxis j)^2).trans k
  have w := (physical_hartree_self_consistent (n:=n) (M:=M) p zero_le_one he s).1 i
  have point (x : Ph) : forceSiteTerm cH i b x≤
      18*(x.1 i^4+b x^4)+36*K*(x.1 i^4+(1/ν^2)^2) := by
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left k (by positivity : 0≤2*forceSlope cH i x^2)).trans ?_)
    · nlinarith [sq_nonneg (x.1 i^2-b x^2)]
    · rw [mul_comm 36 K,mul_assoc K 36,mul_comm _ K]
      apply mul_le_mul_of_nonneg_left _ kp
      unfold forceSlope
      nlinarith [sq_nonneg (x.1 i^2+cH i),pow_le_pow_left₀ w.1.le w.2 2]
  have a := (physical_temperate_integrable p zero_le_one he ((phase_position_temperate i).pow 4)).1
  have d := (physical_temperate_integrable p zero_le_one he (b.hasTemperateGrowth.pow 4)).1
  have h := a.add (integrable_const ((1/ν^2)^2))
  have r := (a.add d).const_mul (18:ℝ)
  have t := h.const_mul (36*K)
  refine (integral_mono (physical_temperate_integrable p zero_le_one he
    (force_site_term_growth cH i b)).1 (r.add t) point).trans ?_
  erw [integral_add r t,integral_const_mul,integral_const_mul,integral_add a d,
    integral_add a (integrable_const _),integral_const,probReal_univ,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (position_four p he s i) (true_force_linear p he s b k)) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (position_four p he s i) (le_refl _)) (by positivity))

end
end SlabHeat3D
