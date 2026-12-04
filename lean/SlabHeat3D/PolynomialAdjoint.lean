import SlabHeat3D.TrialDynkin

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

def momentumReversalLinear (n M : ℕ) : Phase n M →L[ℝ] Phase n M :=
  (ContinuousLinearMap.fst ℝ (Field n M) (Field n M)).prod (-(ContinuousLinearMap.snd ℝ (Field n M) (Field n M)))

theorem momentum_reverse_temperate : HasTemperateGrowth (momentumReverse (n:=n) (M:=M)) :=
  (momentumReversalLinear n M).hasTemperateGrowth

private theorem reverse_integral {f : Phase n M → ℝ} (hf : Measurable f) :
    (∫ x,f (momentumReverse x) ∂G)=∫ x,f x ∂G := by
  have h := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  rw [←integral_map h.aemeasurable hf.aestronglyMeasurable,h.map_eq]

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- The true equilibrium two-time pairing reverses its endpoints and
all momenta. Both tests may be unbounded. -/
theorem physical_micro_pair_reversal (hn : 0<n) {a f : Phase n M → ℝ} (ha : Measurable a)
    (hf : Measurable f) {t : ℝ} (ht : 0≤t) :
    microPair ν g ε a f t=microPair ν g ε (f ∘ momentumReverse) (a ∘ momentumReverse) t := by
  let J := momentumReverse (n:=n) (M:=M)
  have mJ : Measurable J := momentum_reverse_temperate.1.continuous.measurable
  rcases ht.eq_or_lt with he|ht
  · subst t; rw [physical_micro_pair_zero hν hg hε ha hf,
      physical_micro_pair_zero hν hg hε (hf.comp mJ) (ha.comp mJ)]
    exact (reverse_integral (ν:=ν) (g:=g) (ε:=ε) (f:=fun x => a x*f x) (ha.mul hf)).symm.trans
      (integral_congr_ae (ae_of_all _ (fun _ => mul_comm ..)))
  let T : ℝ≥0 := ⟨t,ht.le⟩
  let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
  let V := fun p : C(unitInterval,Phase n M) => a (p 0)*f (p 1)
  have mV : Measurable V := (ha.comp (continuous_eval_const _).measurable).mul
    (hf.comp (continuous_eval_const _).measurable)
  have h := equilibrium_path_reversal (n:=n) (M:=M) hν hg hε hn (T:=T) ht
  have e := congrArg (fun μ => ∫ p,V p ∂μ) h
  change (∫ p,V p ∂(P).map (equilibriumPath hν hg hε T))=(∫ p,V p ∂(P).map (pathReverse ∘ equilibriumPath hν hg hε T)) at e
  rw [integral_map (equilibriumPath_measurable hν hg hε).aemeasurable mV.aestronglyMeasurable,
    integral_map (pathReverse_measurable.comp (equilibriumPath_measurable hν hg hε)).aemeasurable mV.aestronglyMeasurable] at e
  simp only [V,Function.comp_apply,pathReverse,equilibriumPath,ContinuousMap.coe_mk,
    unitInterval.symm_zero,unitInterval.symm_one,show ((0:unitInterval):ℝ)=0 from rfl,show ((1:unitInterval):ℝ)=1 from rfl,mul_zero,mul_one,
    microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at e
  unfold microPair
  apply e.trans; apply integral_congr_ae; exact ae_of_all _ (fun _ => mul_comm ..)

/-- On the actual smooth Gibbs core the adjoint of -n L is its
conjugate by momentum reversal. No adjoint-domain equality is assumed. -/
theorem physical_transit_core_adjoint (hn : 0<n) {a f : Phase n M → ℝ}
    (ha : HasTemperateGrowth a) (hf : HasTemperateGrowth f) :
    (∫ x,a x*(-(n:ℝ)*generator ν g ε 0 f x) ∂G)=
    ∫ x,(-(n:ℝ)*generator ν g ε 0 (a ∘ momentumReverse) (momentumReverse x))*f x ∂G := by
  let J := momentumReverse (n:=n) (M:=M)
  have ar := ha.comp (momentum_reverse_temperate (n:=n) (M:=M))
  have fr := hf.comp (momentum_reverse_temperate (n:=n) (M:=M))
  have h1 := physical_micro_pair_right_derivative hν hg hε hn ha.1.continuous.measurable
    (physical_trial_L2 hν hg hε ha) hf (s:=0) le_rfl
  have h2 := physical_micro_pair_right_derivative hν hg hε hn fr.1.continuous.measurable
    (physical_trial_L2 hν hg hε fr) ar (s:=0) le_rfl
  have rev := fun {t : ℝ} (ht : 0≤t) => physical_micro_pair_reversal hν hg hε hn ha.1.continuous.measurable hf.1.continuous.measurable ht
  have h3 := h2.congr (f₁:=microPair ν g ε a f) (fun _ h => rev (le_of_lt h)) (rev le_rfl)
  have e := (uniqueDiffWithinAt_Ioi (0:ℝ)).eq_deriv _ h1 h3
  have hl := physical_trial_generator_temperate ν g ε 0 hf
  have hlr := physical_trial_generator_temperate ν g ε 0 ar
  rw [physical_micro_pair_zero hν hg hε ha.1.continuous.measurable hl.1.continuous.measurable,
    physical_micro_pair_zero hν hg hε fr.1.continuous.measurable hlr.1.continuous.measurable] at e
  have r := reverse_integral (ν:=ν) (g:=g) (ε:=ε)
    (f:=fun x => (f ∘ J) x*generator ν g ε 0 (a ∘ J) x) (fr.1.continuous.measurable.mul hlr.1.continuous.measurable)
  simp only [J,Function.comp_apply,momentumReverse,neg_neg] at r
  simp only [Function.comp_apply,momentumReverse] at e
  rw [←r] at e
  calc
    _ = -(n:ℝ)*∫ x,a x*generator ν g ε 0 f x ∂G := by rw [←integral_const_mul]; congr 1; funext x; ring
    _ = _ := by rw [e,←integral_const_mul]; congr 1; funext x; dsimp only [Function.comp_apply,momentumReverse]; ring

end
end SlabHeat3D
