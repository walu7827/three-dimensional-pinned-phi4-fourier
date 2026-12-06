import SlabHeat3D.GradientMoments
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "b" => gradientDrift ν g ε c h

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {A : Z → ℝ}

/-- One bound for values and first derivatives over a random ball,
without any independence requirement on its radius. -/
theorem moment_test_bound (a : MomentBound μ A) {f : Ph → ℝ} (hf : TG f) :
    ∃ B,MomentBound μ B ∧ ∀ z x,‖x‖≤A z → |f x|≤B z ∧ ‖fderiv ℝ f x‖≤B z := by
  obtain ⟨k,C,hC,e⟩ := hf.norm_iteratedFDeriv_le_uniform 1
  refine ⟨_,moment_mul (moment_constant hC)
    (moment_pow (moment_add (moment_constant zero_le_one) a) k),?_⟩
  intro z x hx
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0≤1+‖x‖ by positivity) (add_le_add le_rfl hx) k) hC
  have u := e 0 (by decide) x
  have v := e 1 le_rfl x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at u
  rw [norm_iteratedFDeriv_one] at v
  exact ⟨u.trans d,v.trans d⟩

theorem phase_unit_bounds (i : I) :
    ‖((Pi.single i 1,0) : Ph)‖≤1 ∧ ‖momentumDirection i‖≤1 := by
  have a : ‖(Pi.single i (1:ℝ) : Conf)‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [Pi.single_apply]
    split <;> simp
  simp only [momentumDirection,Prod.norm_def,norm_zero,max_le_iff]
  exact ⟨⟨a,zero_le_one⟩,zero_le_one,a⟩

theorem moment_drift_bound (a : MomentBound μ A) :
    ∃ B,MomentBound μ B ∧ ∀ z x,‖x‖≤A z → ‖b x‖≤B z := by
  obtain ⟨B,d,e⟩ := moment_test_bound a (static_energy_growth ν g ε c h)
  refine ⟨B,d,fun z x hx => ?_⟩
  have t (v : Ph) (hv : ‖v‖≤1) : ‖-fderiv ℝ (staticEnergy ν g ε c h) x v‖≤B z := by
    rw [norm_neg]
    exact ((fderiv ℝ (staticEnergy ν g ε c h) x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (e z x hx).2)
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (d.pos z)).mpr fun i => t _ (phase_unit_bounds i).1)
    ((pi_norm_le_iff_of_nonneg (d.pos z)).mpr fun i => t _ (phase_unit_bounds i).2)

include hν hg he hc hh in
theorem static_norm_moments : MomentBound ρ (fun x => ‖x‖) := by
  have a : MomentBound ρ mixRadius :=
    ⟨mix_radius_growth.1.continuous.measurable,fun x => (norm_nonneg x).trans (mix_radius_bound x),
      fun k => static_integrable hν hg he c hc hh (mix_radius_growth.pow k)⟩
  exact moment_smaller a measurable_id.norm norm_nonneg mix_radius_bound

end
end SlabHeat3D
