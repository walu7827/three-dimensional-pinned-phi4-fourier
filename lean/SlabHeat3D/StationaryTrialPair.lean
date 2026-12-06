import SlabHeat3D.WeightedGenerator
import SlabHeat3D.WeightedRestart
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.L2Space

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

def microPair (ν g ε : ℝ) (a f : Phase n M → ℝ) (t : ℝ) :=
  ∫ z : PreparedSample n M,a z.1*f (microPath ν g ε 0 z t) ∂preparedLaw n M ν g ε

/-- Time continuity of the true two-time correlation, with a possibly
unbounded initial L² weight and an unbounded continuous L² terminal test.
Stationarity and continuous paths give strong L² continuity. -/
theorem physical_micro_pair_continuous (hn : 0<n) {a f : Phase n M → ℝ}
    (ha : MemLp a 2 G) (hc : Continuous f) (hf : MemLp f 2 G) :
    Continuous (microPair ν g ε a f) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let A := fun z : PreparedSample n M => a z.1
  let Y := fun (t : ℝ) (z : PreparedSample n M) => f (microPath ν g ε 0 z t)
  have hA : MemLp A 2 P := ha.comp_measurePreserving measurePreserving_fst
  have hY (t : ℝ) : MemLp (Y t) 2 P := hf.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn t.toNNReal)
  let T := fun t => (hY t).toLp (Y t)
  have hi (t : ℝ) : inner ℝ (hA.toLp A) (T t)=microPair ν g ε a f t := by
    rw [L2.inner_def]
    apply integral_congr_ae; filter_upwards [hA.coeFn_toLp,(hY t).coeFn_toLp] with z hz hb
    change inner ℝ ((hA.toLp A) z) (((hY t).toLp (Y t)) z)=A z*Y t z
    rw [hz,hb]; change Y t z*A z=A z*Y t z; ring
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  have hid (i : ℕ) : IdentDistrib (Y (u i)) (Y (u 0)) P P :=
    ((preparedState_equilibrium_law hn hν hg hε (u i).toNNReal).identDistrib
      (preparedState_equilibrium_law hn hν hg hε (u 0).toNNReal)).comp hc.measurable
  have hui := MemLp.uniformIntegrable_of_identDistrib (f:=fun i => Y (u i)) (j:=0) (by norm_num : 1≤(2:ℝ≥0∞)) (by norm_num) (hY (u 0)) hid
  have hlim := tendsto_Lp_finite_of_tendsto_ae (by norm_num : 1≤(2:ℝ≥0∞)) (by norm_num)
    (fun i => (hY (u i)).aestronglyMeasurable) (hY t) hui.2.1 (ae_of_all _ (fun z =>
      ((hc.comp ((preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal)).continuousAt.tendsto.comp hu)))
  have hl : Tendsto (fun i => T (u i)) atTop (𝓝 (T t)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr hlim
  have h := (tendsto_const_nhds (x:=hA.toLp A)).inner (𝕜:=ℝ) hl
  simpa only [hi] using h

theorem physical_micro_pair_zero {a f : Phase n M → ℝ} (ha : Measurable a) (hf : Measurable f) :
    microPair ν g ε a f 0=∫ x,a x*f x ∂G := by
  unfold microPair; simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  exact prepared_initial_law.integral_comp (f:=fun x => a x*f x) (ha.mul hf).aestronglyMeasurable

end
end SlabHeat3D
