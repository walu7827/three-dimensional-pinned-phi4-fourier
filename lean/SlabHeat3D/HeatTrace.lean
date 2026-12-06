import SlabHeat3D.PhaseNormals
import SlabHeat3D.HeatStaticParts

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "H" => staticEnergy ν g ε c h

theorem phase_pair_trace (f l : Ph → ℝ) (x : Ph) :
    (∫ a,fderiv ℝ f x (v a)*fderiv ℝ l x (v a) ∂γ)=
      ∑ i,(positionD i f x*positionD i l x+momentumD i f x*momentumD i l x) := by
  rw [phase_normal_quadratic,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  rw [add_comm]
  simp [phaseUnit,positionD,momentumD]

theorem phase_drift_trace (f l : Ph → ℝ) (x : Ph) :
    (∫ a,fderiv ℝ f x (v a)*(l x*fderiv ℝ H x (v a)) ∂γ)=
      -(fderiv ℝ f x (b x)*l x) := by
  simp_rw [mul_left_comm (fderiv ℝ f x _) (l x)]
  rw [integral_const_mul,phase_normal_quadratic,Fintype.sum_prod_type,Fintype.sum_bool,
    fderiv_phase_sum f x (b x)]
  have e (i : I) : fderiv ℝ f x (phaseUnit (false,i))*fderiv ℝ H x (phaseUnit (false,i))=
      -( (b x).1 i*positionD i f x) := by
    change positionD i f x*positionD i H x= -(-positionD i H x*positionD i f x)
    ring
  have p (i : I) : fderiv ℝ f x (phaseUnit (true,i))*fderiv ℝ H x (phaseUnit (true,i))=
      -( (b x).2 i*momentumD i f x) := by
    change momentumD i f x*momentumD i H x= -(-momentumD i H x*momentumD i f x)
    ring
  simp_rw [e,p,Finset.sum_neg_distrib]
  ring

end
end SlabHeat3D
