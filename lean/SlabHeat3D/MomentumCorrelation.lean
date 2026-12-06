import SlabHeat3D.MomentumPair
import SlabHeat3D.OrderedPair
import SlabHeat3D.SourceCorrelation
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

theorem parity_centered (p : Field n M) :
    (∑ b : BathPort M, bathParity b*(p (heatSite b)^2-1))=2*sigma p := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [bathParity,heatSite,sigma]
  ring

theorem parity_square (p : Field n M) :
    (∑ d : BathPort M, bathParity d*p (heatSite d)^2)=2*sigma p := by
  rw [←parity_centered]
  have e : (∑ d : BathPort M, bathParity d)=0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [bathParity]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,e,sub_zero]

def variationCorrelation (n M : ℕ) [NeZero M] (ν g ε t : ℝ) :=
  (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
    (∫ z, pairedVariation ν g ε t (heatSite d) (heatSite b) z ∂preparedLaw n M ν g ε))/(2*area M)

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem source_product_ports (t : ℝ) (z : Ω) :
    equilibriumSourceAt ν g ε 0 z*equilibriumSourceAt ν g ε t z =
      (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
        (initialScore (heatSite b) z*terminalP ν g ε t (heatSite d) z^2))/4 := by
  have e : equilibriumSourceAt ν g ε 0 z=sigma z.1.2 := by
    simp [equilibriumSourceAt,microPath,preparedState_zero hν hg he]
  have a := congrArg₂ (·*·) (parity_centered z.1.2)
    (parity_square (microPath ν g ε 0 z t).2)
  dsimp only at a
  rw [Finset.sum_mul] at a
  simp_rw [Finset.mul_sum] at a
  rw [e,eq_div_iff (by norm_num : (4:ℝ)≠0)]
  calc
    _ = 2*sigma z.1.2*(2*sigma (microPath ν g ε 0 z t).2) := by unfold equilibriumSourceAt; ring
    _ = _ := a.symm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
      unfold initialScore terminalP
      ring)

/-- Round 1 (5) on the actual Gibbs preparation. The area appears once. -/
theorem source_variation_identity {t : ℝ} (ht : 0≤t) :
    sourceCorrelation n M ν g ε t/area M=variationCorrelation n M ν g ε t := by
  let s : Icc (0:ℝ) (t.toNNReal:ℝ) := ⟨t,ht,by simp [Real.coe_toNNReal t ht]⟩
  let F := fun (b d : BathPort M) (z : Ω) => bathParity b*bathParity d*
    (initialScore (heatSite b) z*terminalP ν g ε t (heatSite d) z^2)
  have i (b d) : Integrable (F b d) μ₀ :=
    (score_square_integrable hν hg he s (heatSite d) (heatSite b)).const_mul _
  have j (b) : Integrable (fun z => ∑ d, F b d z) μ₀ :=
    integrable_finset_sum _ (fun d _ => i b d)
  unfold sourceCorrelation variationCorrelation
  simp_rw [source_product_ports hν hg he]
  rw [integral_div,integral_finset_sum _ (fun b _ => j b)]
  have k (b) : (∫ z, (∑ d, F b d z) ∂μ₀)=
      2*(∑ d : BathPort M, bathParity b*bathParity d*
        (∫ z, pairedVariation ν g ε t (heatSite d) (heatSite b) z ∂μ₀)) := by
    rw [integral_finset_sum _ (fun d _ => i b d),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold F
    rw [integral_const_mul]
    have a := momentum_pair (n:=n) hν hg he s (heatSite d) (heatSite b)
    change (∫ z, initialScore (heatSite b) z*terminalP ν g ε t (heatSite d) z^2 ∂μ₀)=
      2*(∫ z, pairedVariation ν g ε t (heatSite d) (heatSite b) z ∂μ₀) at a
    rw [a]
    ring
  change (∑ b, (∫ z, (∑ d, F b d z) ∂μ₀))/4/area M=_
  simp_rw [k,←Finset.mul_sum]
  ring


end
end SlabHeat3D
