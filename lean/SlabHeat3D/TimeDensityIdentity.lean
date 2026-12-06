import SlabHeat3D.SignedTimeDensity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {T : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

variable (b : ℝ → ℂ) (K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2)

local notation "F" => densitySlice hν hg he hs b K T
local notation "j" => signedTimeDensity hν hg he hs b K T

include hn in
theorem density_frequency_time (ht : 0≤T) {w : ℝ → ℂ} (hw : MemLp w 2 μ₀) (η : ℝ) :
    densityFrequency hν hg he hs T w b K η=∫ t,w t*F η t ∂μ₀ := by
  unfold densityFrequency
  dsimp only
  rw [←raised_read_eq hν hg he hn hs b ht,layer_functional U
    (weighted_cont_mem hw (phase_cont (η/n)))]
  apply integral_congr_ae
  filter_upwards with t
  rw [density_slice_eq hν hg he hn hs b K ht,mul_assoc]

include hn in
theorem signed_time_continuous (ht : 0≤T)
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) : Continuous j :=
  (density_slice_section hν hg he hn hs b K ht (w:=fun _ => 0) MemLp.zero h).cont

include hn in
/-- R21 (181), including absolute integrability for the exchange.
The same density works for every frequency-independent L² test. -/
theorem time_density_identity (ht : 0≤T)
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ₀) :
    Integrable (densityFrequency hν hg he hs T w b K) ∧
    Integrable (fun t => w t*j t) μ₀ ∧
    (∫ η,densityFrequency hν hg he hs T w b K η)=∫ t,w t*j t ∂μ₀ := by
  have d := density_slice_section hν hg he hn hs b K ht hw h
  have i : Integrable (Function.uncurry (fun η t => w t*F η t)) (volume.prod μ₀) := d.joint
  refine ⟨?_,(weighted_cont_mem hw d.cont).integrable (by norm_num),?_⟩
  · rw [funext (density_frequency_time hν hg he hn hs b K ht hw)]
    exact i.integral_prod_left
  · simp_rw [density_frequency_time hν hg he hn hs b K ht hw]
    rw [integral_integral_swap i]
    simp only [integral_const_mul,signedTimeDensity]

end
end SlabHeat3D
