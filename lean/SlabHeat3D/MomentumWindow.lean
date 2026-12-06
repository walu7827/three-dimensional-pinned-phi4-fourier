import SlabHeat3D.MomentumCorrelation
import SlabHeat3D.PhysicalHeatResponse
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

local notation "W" => WindowControl (n:=n) (M:=M) ν g ε T
local notation "μ₀" => preparedLaw n M ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem physical_momentum_slice {t : ℝ} (ht : 0≤t) (d b : I) (z : Ω) :
    let f := fun u => (microPath ν g ε 0
      ((z.1.1,Function.update z.1.2 b u),z.2) t).2 d
    ContDiff ℝ ∞ f ∧ deriv f (z.1.2 b)=momentumJ ν g ε t d b z ∧
      deriv (deriv f) (z.1.2 b)=momentumZ ν g ε t d b z := by
  let s : Icc (0:ℝ) (t.toNNReal:ℝ) := ⟨t,ht,Real.le_coe_toNNReal _⟩
  let F := fun x => terminalP ν g ε t d (x,z.2)
  have h : ContDiff ℝ ∞ F := momentum_read_smooth hν hg he s z.2 d
  have c : ContDiff ℝ ∞ (fun u : ℝ => (z.1.1,Function.update z.1.2 b u)) := by
    apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro i
    by_cases e : i=b
    · subst i
      simpa using (contDiff_id : ContDiff ℝ ∞ (fun u : ℝ => u))
    · simp only [Function.update_of_ne e]
      exact contDiff_const
  refine ⟨h.comp c,?_,?_⟩
  · have e := deriv_momentum_slice h z.1.1 z.1.2 b (z.1.2 b)
    rw [Function.update_eq_self] at e
    exact e
  change deriv (deriv (fun u => F (z.1.1,Function.update z.1.2 b u))) (z.1.2 b)=_
  rw [funext (deriv_momentum_slice h z.1.1 z.1.2 b),
    deriv_momentum_slice (momentum_smoothD h b),Function.update_eq_self]
  rfl

theorem transition_variation_identity (hn : 0<n) {t : ℝ} (ht : 0≤t) :
    (∫ x, sigma x.2*equilibriumTransition ν g ε t (fun y => sigma y.2) x
      ∂gibbs n M ν g ε)/area M=variationCorrelation n M ν g ε t := by
  rw [←sourceCorrelation_transition hν hg he hn,source_variation_identity hν hg he ht]

theorem variation_continuous_on (hn : 0<n) (T : ℝ≥0) :
    ContinuousOn (variationCorrelation n M ν g ε) (Icc 0 (T:ℝ)) := by
  obtain ⟨_,_,a⟩ := biased_source_time_control (M:=M) hν hg he hn T
  apply ((a 0 (by norm_num)).2.1.div_const (area M)).congr
  intro t ht
  rw [←source_variation_identity hν hg he ht.1]
  simp only [sourceCorrelation,equilibriumSourceAt,microPath,Real.toNNReal_zero,
    preparedState_zero hν hg he,biasedSourceCorrelation]

/-- The original finite-time heat response, with both terms of (5) retained. -/
theorem heat_variation_window (hn : 0<n) (hT : 0<T) :
    let k := fun t => (1-t/(T:ℝ))*variationCorrelation n M ν g ε t
    IntervalIntegrable k volume 0 T ∧
    deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))=
      1/2-(∫ t in (0:ℝ)..(T:ℝ), k t) := by
  intro k
  have c : ContinuousOn k (Icc 0 (T:ℝ)) :=
    (continuousOn_const.sub (continuousOn_id.div_const _)).mul (variation_continuous_on hν hg he hn T)
  refine ⟨c.intervalIntegrable_of_Icc T.coe_nonneg,?_⟩
  refine (physical_net_heat_response (M:=M) hν hg he hn hT).1.trans
    ((equilibrium_V_correlation hν hg he hn hT).trans ?_)
  rw [←intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le T.coe_nonneg] at ht
  dsimp only [k]
  rw [←source_variation_identity hν hg he ht.1]
  ring


end
end SlabHeat3D
