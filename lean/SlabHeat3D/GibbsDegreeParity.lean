import SlabHeat3D.GibbsBoundaryNorm

namespace SlabHeat3D
open MeasureTheory Function Set
open scoped ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Simultaneously changing all positions and momenta preserves the
authentic Gibbs measure, including its anharmonic position density. -/
theorem physical_gibbs_global_sign (ν g ε : ℝ) :
    MeasurePreserving (fun x : Phase n M => -x) (gibbs n M ν g ε) (gibbs n M ν g ε) := by
  let w := fun x : Phase n M => ENNReal.ofReal (weight ν g ε x.1 x.2/partition n M ν g ε)
  let μ := (volume : Measure (Phase n M))
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  have hneg : MeasurePreserving (fun x : Phase n M => -x) μ μ :=
    (Measure.measurePreserving_neg (volume : Measure (Field n M))).prod (Measure.measurePreserving_neg (volume : Measure (Field n M)))
  have mw : Measurable w := (((weight_continuous ν g ε).measurable.div_const _).ennreal_ofReal)
  have ew (x : Phase n M) : w (-x)=w x := by
    have e := (physical_energy_polynomial ν g ε).parity x
    norm_num at e
    change ENNReal.ofReal (Real.exp (-energy ν g ε (-x))/_)=ENNReal.ofReal (Real.exp (-energy ν g ε x)/_)
    rw [e]
  change MeasurePreserving _ (μ.withDensity w) (μ.withDensity w)
  refine ⟨hneg.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply hneg.measurable hA,withDensity_apply _ (hneg.measurable hA),withDensity_apply _ hA,
    ←lintegral_indicator (hneg.measurable hA),←lintegral_indicator hA]
  have eq : ((fun x : Phase n M => -x) ⁻¹' A).indicator w=fun x => A.indicator w (-x) := by
    funext x; by_cases h : -x∈A <;> simp [Set.indicator,h,ew]
  rw [eq]
  exact hneg.lintegral_comp (mw.indicator hA)

theorem physical_gibbs_even_odd_orthogonal (ν g ε : ℝ) {j k : ℕ} {f a : Phase n M → ℝ}
    (hf : ParityPolynomial (Phase n M) (2*j) f) (ha : ParityPolynomial (Phase n M) (2*k+1) a) :
    (∫ x,f x*a x ∂gibbs n M ν g ε)=0 := by
  have m := physical_gibbs_global_sign (n:=n) (M:=M) ν g ε
  have h : (∫ x,f (-x)*a (-x) ∂gibbs n M ν g ε)=∫ x,f x*a x ∂gibbs n M ν g ε := by
    rw [←integral_map m.aemeasurable (f:=fun x => f x*a x)
      (hf.temperate.1.continuous.measurable.mul ha.temperate.1.continuous.measurable).aestronglyMeasurable,m.map_eq]
  have eq (x : Phase n M) : f (-x)*a (-x)= -(f x*a x) := by
    rw [hf.parity,ha.parity,pow_add,pow_mul,pow_mul]; norm_num
  simp_rw [eq] at h; rw [integral_neg] at h; linarith

/-- An even input cannot couple to an odd polynomial through the
original generator, in addition to the same-parity bandwidth. -/
theorem physical_generator_opposite_parity (ν g ε : ℝ) {j k : ℕ} {f a : Phase n M → ℝ}
    (hf : ParityPolynomial (Phase n M) (2*j) f) (ha : ParityPolynomial (Phase n M) (2*k+1) a) :
    (∫ x,transitK ν g ε f x*a x ∂gibbs n M ν g ε)=0 :=
  physical_gibbs_even_odd_orthogonal ν g ε (j:=j+1)
    (by simpa only [Nat.mul_succ] using physical_transitK_degree ν g ε hf) ha

end
end SlabHeat3D
