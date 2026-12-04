import SlabHeat3D.GibbsProduct
namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Coordinates of two independent position samples, prior to averaging:
the midpoint and half-difference. -/
def toReplica (n M : ℕ) : Phase n M ≃ₗ[ℝ] Phase n M where
  toFun z := (((2:ℝ)⁻¹) • (z.1+z.2),((2:ℝ)⁻¹) • (z.1-z.2))
  invFun z := (z.1+z.2,z.1-z.2)
  left_inv z := by ext i <;> simp <;> ring
  right_inv z := by ext i <;> simp <;> ring
  map_add' x y := by ext i <;> simp <;> ring
  map_smul' a x := by ext i <;> simp <;> ring

def replicaJacobian (n M : ℕ) : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (toReplica n M : Phase n M →ₗ[ℝ] Phase n M))⁻¹|

/-- The positive-measure change of variables for the *actual normalized*
two-sample law. A common, explicit Jacobian and the full midpoint weight
are retained, so the conditional partition is never set to one. -/
theorem original_replica_transport {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (F : Phase n M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,F z ∂(slabPositions n M ν g ε).prod (slabPositions n M ν g ε))=
    replicaJacobian n M*∫⁻ s : Field n M,
      ENNReal.ofReal ((positionPrefactor n M ν g ε)^2*Real.exp (-(2*potential ν g ε s)))*
      ∫⁻ r : Field n M,ENNReal.ofReal (replicaWeight ν g ε s r)*F (s+r,s-r) := by
  let e := toReplica n M
  let W := positionWeight (n:=n) (M:=M) ν g ε
  let f := fun z : Phase n M => (ENNReal.ofReal (W z.1)*ENNReal.ofReal (W z.2))*F z
  let J := replicaJacobian n M
  let A := fun s : Field n M => ENNReal.ofReal ((positionPrefactor n M ν g ε)^2*Real.exp (-(2*potential ν g ε s)))
  let w := fun p : Phase n M => ENNReal.ofReal (replicaWeight ν g ε p.1 p.2)
  have hw : Measurable (fun q => ENNReal.ofReal (W q)) := (positionWeight_continuous ν g ε).measurable.ennreal_ofReal
  have hfm : Measurable f := ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul hF
  haveI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  haveI : (volume : Measure (Phase n M)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have he : Measure.map e (volume : Measure (Phase n M))=J • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ e.isUnit_det'.ne_zero
  have hE : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hB : Measurable e.symm := e.symm.toContinuousLinearEquiv.continuous.measurable
  have chart : (∫⁻ z : Phase n M,f z)=J*∫⁻ z : Phase n M, f (e.symm z) := by
    have H := lintegral_map (μ:=(volume : Measure (Phase n M))) (hfm.comp hB) hE
    change (∫⁻ z,f (e.symm z) ∂Measure.map e volume)=∫⁻ z,f (e.symm (e z)) at H
    rw [he,lintegral_smul_measure,smul_eq_mul] at H
    simpa only [LinearEquiv.symm_apply_apply] using H.symm
  have hwN (q : Field n M) : 0≤W q := mul_nonneg (positionPrefactor_pos hν hg hε).le (Real.exp_pos _).le
  have hpoint (p : Phase n M) : f (e.symm p)=A p.1*(w p*F (p.1+p.2,p.1-p.2)) := by
    change (ENNReal.ofReal (W (p.1+p.2))*ENNReal.ofReal (W (p.1-p.2)))*_=_
    rw [←ENNReal.ofReal_mul (hwN _),←mul_assoc]; congr 1
    change ENNReal.ofReal (_*_)=ENNReal.ofReal (_*_)*ENNReal.ofReal (Real.exp _)
    rw [←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    congr 1; dsimp only [W,positionWeight]
    rw [show ∀ (a x y : ℝ),(a*Real.exp x)*(a*Real.exp y)=a^2*Real.exp (x+y) by intro a x y; rw [Real.exp_add]; ring,
        mul_assoc,←Real.exp_add,←neg_add,original_replica_energy]
    congr 2; ring
  rw [slabPositions,prod_withDensity hw hw]
  change (∫⁻ z,F z ∂(volume : Measure (Phase n M)).withDensity (fun z => ENNReal.ofReal (W z.1)*ENNReal.ofReal (W z.2)))=_
  have hdens : Measurable (fun z : Phase n M => ENNReal.ofReal (W z.1)*ENNReal.ofReal (W z.2)) := (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hF]
  change (∫⁻ z : Phase n M,f z)=_
  rw [chart]
  have hP := lintegral_prod (μ:=(volume : Measure (Field n M))) (ν:=(volume : Measure (Field n M))) (fun z : Phase n M => f (e.symm z)) (hfm.comp hB).aemeasurable
  change (∫⁻ z : Phase n M,f (e.symm z))=_ at hP
  rw [hP]
  apply congrArg (J*·); apply lintegral_congr; intro s
  simp_rw [hpoint]; rw [lintegral_const_mul']
  exact ENNReal.ofReal_ne_top

end
end SlabHeat3D
