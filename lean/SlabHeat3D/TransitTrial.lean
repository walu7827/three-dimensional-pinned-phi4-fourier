import SlabHeat3D.TrialDynkin
import SlabHeat3D.TransitRecordCosts

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

attribute [local fun_prop] phase_momentum_temperate

theorem transit_source_temperate : HasTemperateGrowth (transitSource (n:=n) (M:=M)) := by
  unfold transitSource sigma
  simp only [div_eq_mul_inv]
  fun_prop

def transitTrialResidual (ν g ε : ℝ) (p : Phase n M → ℝ) (x : Phase n M) :=
  transitSource x+(n:ℝ)*generator ν g ε 0 p x

theorem transit_trial_residual_temperate (ν g ε : ℝ) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p) :
    HasTemperateGrowth (transitTrialResidual ν g ε p) := by
  unfold transitTrialResidual
  have h := physical_trial_generator_temperate ν g ε 0 hp
  exact transit_source_temperate.add ((HasTemperateGrowth.const _).mul h)

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

theorem physical_lag_micro_pair (hn : 0<n) {f : Phase n M → ℝ} (h2 : MemLp f 2 G) (r : ℝ) :
    transitLag ν g ε f r=microPair ν g ε transitSource f ((n:ℝ)*r) := by
  rw [physical_transit_lag_sample hν hg hε hn h2]
  unfold microPair transitSource
  simp_rw [mul_assoc]; rw [integral_const_mul]
  simp only [equilibriumSourceAt,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]

theorem physical_transit_lag_continuous (hn : 0<n) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    Continuous (transitLag ν g ε f) := by
  have h2 := physical_trial_L2 hν hg hε hf
  rw [funext (physical_lag_micro_pair hν hg hε hn h2)]
  exact (physical_micro_pair_continuous hν hg hε hn (physical_trial_L2 hν hg hε transit_source_temperate)
    hf.1.continuous h2).comp (continuous_const.mul continuous_id)

theorem physical_transit_trial_prefix (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {r : ℝ} (hr : 0≤r) :
    (n:ℝ)*(∫ u in (0:ℝ)..r,transitLag ν g ε (generator ν g ε 0 p) u)=
      transitLag ν g ε p r-∫ x,transitSource x*p x ∂G := by
  have hl := physical_trial_generator_temperate ν g ε 0 hp
  simp_rw [physical_lag_micro_pair hν hg hε hn (physical_trial_L2 hν hg hε hl)]
  rw [physical_lag_micro_pair hν hg hε hn (physical_trial_L2 hν hg hε hp)]
  have h := physical_micro_pair_dynkin hν hg hε hn transit_source_temperate.1.continuous.measurable
    (physical_trial_L2 hν hg hε transit_source_temperate) hp (mul_nonneg (Nat.cast_nonneg n) hr)
  rw [h]
  simpa only [smul_eq_mul,mul_zero] using intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=r) (microPair ν g ε transitSource (generator ν g ε 0 p)) (n:ℝ)

theorem physical_transit_residual_lag (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p) (r : ℝ) :
    transitLag ν g ε (transitTrialResidual ν g ε p) r=
      transitLag (n:=n) (M:=M) ν g ε transitSource r+(n:ℝ)*transitLag ν g ε (generator ν g ε 0 p) r := by
  let B := transitSource (n:=n) (M:=M)
  let L := generator ν g ε 0 p
  let X := fun z : PreparedSample n M => microPath ν g ε 0 z ((n:ℝ)*r)
  have hb := physical_trial_L2 hν hg hε (n:=n) (M:=M) transit_source_temperate
  have hl := physical_trial_L2 hν hg hε (physical_trial_generator_temperate ν g ε 0 hp)
  have hz := physical_trial_L2 hν hg hε (transit_trial_residual_temperate ν g ε hp)
  rw [physical_lag_micro_pair hν hg hε hn hz,physical_lag_micro_pair hν hg hε hn hb,physical_lag_micro_pair hν hg hε hn hl]
  have hA : MemLp (fun z : PreparedSample n M => B z.1) 2 P := hb.comp_measurePreserving measurePreserving_fst
  have hX : MeasurePreserving X P G := equilibrium_state_measurePreserving hν hg hε hn _
  have iB := hA.integrable_mul (hb.comp_measurePreserving hX)
  have iL := hA.integrable_mul (hl.comp_measurePreserving hX)
  change (∫ z,B z.1*(B (X z)+(n:ℝ)*L (X z)) ∂P)=_
  have eq (z : PreparedSample n M) : B z.1*(B (X z)+(n:ℝ)*L (X z))=
      B z.1*B (X z)+(n:ℝ)*(B z.1*L (X z)) := by ring
  simp_rw [eq]
  rw [integral_add (f:=fun z => B z.1*B (X z)) (g:=fun z => (n:ℝ)*(B z.1*L (X z))) iB (iL.const_mul _),integral_const_mul]
  rfl

end
end SlabHeat3D
