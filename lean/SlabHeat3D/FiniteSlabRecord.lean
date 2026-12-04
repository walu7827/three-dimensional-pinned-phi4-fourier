import SlabHeat3D.TransitTrial
import SlabHeat3D.TransitPlaneReadings

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

def trialIntercept (ν g ε : ℝ) (p : Phase n M → ℝ) :=
  1/2-∫ x,transitSource x*p x ∂gibbs n M ν g ε

def trialRecordBudget (ν g ε : ℝ) (p : Phase n M → ℝ) (s : ℝ) :=
  Real.sqrt (∫ x,p x^2 ∂gibbs n M ν g ε)/Real.sqrt s+
    (2/3)*Real.sqrt s*Real.sqrt (∫ x,transitTrialResidual ν g ε p x^2 ∂gibbs n M ν g ε)

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- Signed identity for the original equilibrium heat: the residual enters
with a minus sign, and the preparation uses the unweighted prefix. -/
theorem physical_finite_slab_record_identity (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {s : ℝ≥0} (hs : 0<s) :
    let T : ℝ≥0 := n*s
    let V := (∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
    V-trialIntercept ν g ε p=(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitLag ν g ε p r)-
      ∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitLag ν g ε (transitTrialResidual ν g ε p) r := by
  let B := transitSource (n:=n) (M:=M)
  let L := generator ν g ε 0 p
  let Z := transitTrialResidual ν g ε p
  let c := fun f : Phase n M → ℝ => transitLag ν g ε f
  let b := ∫ x,B x*p x ∂G
  let w := fun r : ℝ => 1-r/(s:ℝ)
  have hs' : 0<(s:ℝ) := hs
  have hl := physical_trial_generator_temperate ν g ε 0 hp
  have hcB : Continuous (c B) := physical_transit_lag_continuous hν hg hε hn transit_source_temperate
  have hcL : Continuous (c L) := physical_transit_lag_continuous hν hg hε hn hl
  have hcp : Continuous (c p) := physical_transit_lag_continuous hν hg hε hn hp
  have hw : Continuous w := continuous_const.sub (continuous_id.div_const _)
  obtain ⟨hm,C,hC⟩ := physical_transit_lag_control hν hg hε hn hl.1.continuous.measurable (physical_trial_L2 hν hg hε hl)
  have wa : (∫ r in (0:ℝ)..s,w r*c Z r)=(∫ r in (0:ℝ)..s,w r*c B r)+(n:ℝ)*∫ r in (0:ℝ)..s,w r*c L r := by
    have eq (r) : w r*c Z r=w r*c B r+(n:ℝ)*(w r*c L r) := by
      change w r*transitLag ν g ε (transitTrialResidual ν g ε p) r=_
      rw [physical_transit_residual_lag hν hg hε hn hp]; dsimp only [c,B,L]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (f:=fun r => w r*c B r) (g:=fun r => (n:ℝ)*(w r*c L r)) ((hw.mul hcB).intervalIntegrable ..)
      ((continuous_const.mul (hw.mul hcL)).intervalIntegrable ..),intervalIntegral.integral_const_mul]
  have wl : (n:ℝ)*(∫ r in (0:ℝ)..s,w r*c L r)=(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,c p r)-b := by
    have e : (n:ℝ)*(∫ r in (0:ℝ)..s,∫ u in (0:ℝ)..r,c L u)=∫ r in (0:ℝ)..s,c p r-b := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr
      exact physical_transit_trial_prefix hν hg hε hn hp ((uIcc_of_le hs'.le) ▸ hr).1
    rw [show (∫ r in (0:ℝ)..s,w r*c L r)=_ from transit_triangle_as_prefix hm hC hs']
    rw [mul_left_comm,e,intervalIntegral.integral_sub (hcp.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp
  have eqV := (physical_transit_triangle (M:=M) hν hg hε hn hs).2
  dsimp only
  rw [eqV]
  change 1/2-(∫ r in (0:ℝ)..s,w r*c B r)-(1/2-b)=_-(∫ r in (0:ℝ)..s,w r*c Z r)
  rw [wa,wl]
  ring

/-- Both bath readings with the original normalization at microscopic
time n*s, for every smooth temperate trial on the same finite slab. -/
theorem physical_finite_slab_trial_bound (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {s : ℝ≥0} (hs : 0<s) :
    let T : ℝ≥0 := n*s
    let J := deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))
    let V := (∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
    |J-trialIntercept ν g ε p|≤trialRecordBudget ν g ε p s ∧
      |V-trialIntercept ν g ε p|≤trialRecordBudget ν g ε p s := by
  dsimp only
  obtain ⟨hJ,hV⟩ := physical_transit_triangle (M:=M) hν hg hε hn hs
  rw [hJ.trans hV.symm, and_self,physical_finite_slab_record_identity hν hg hε hn hp hs]
  have hz := transit_trial_residual_temperate ν g ε hp
  exact (abs_sub _ _).trans (add_le_add
    (physical_transit_preparation_cost hν hg hε hn hp.1.continuous.measurable (physical_trial_L2 hν hg hε hp) hs)
    (physical_transit_residual_cost hν hg hε hn hz.1.continuous.measurable (physical_trial_L2 hν hg hε hz) hs))

end
end SlabHeat3D
