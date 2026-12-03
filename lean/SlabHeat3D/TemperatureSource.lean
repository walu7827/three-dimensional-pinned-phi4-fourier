import SlabHeat3D.TemperatureFlow

/-! Pathwise temperature derivative of the original time-integrated polynomial
source. The interchange of this derivative and the Gibbs–bath expectation is separate. -/
namespace SlabHeat3D
open Set MeasureTheory
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private abbrev SigPath (T : ℝ≥0) := C(Icc (0:ℝ) (T:ℝ),ℝ)

private def endIntegral (T : ℝ≥0) : SigPath T →L[ℝ] ℝ := by
  let f (S : SigPath T) (s : ℝ) := S (projIcc 0 (T:ℝ) T.coe_nonneg s)
  have hc (S : SigPath T) : Continuous (f S) := S.continuous.comp continuous_projIcc
  let l : SigPath T →ₗ[ℝ] ℝ := {
    toFun := fun S => ∫ s in (0:ℝ)..(T:ℝ), f S s
    map_add' := fun S U => intervalIntegral.integral_add ((hc S).intervalIntegrable ..) ((hc U).intervalIntegrable ..)
    map_smul' := fun a S => intervalIntegral.integral_smul a (f S) }
  apply l.mkContinuous (T:ℝ)
  intro S
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(T:ℝ))
    (f:=f S) (fun s _ => S.norm_coe_le_norm _)
  simpa only [l,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,abs_of_nonneg T.coe_nonneg,mul_comm] using h

private def signal (T : ℝ≥0) (i : Site n M) : ThermalRecord n M T →L[ℝ] SigPath T :=
  (((ContinuousLinearMap.proj (R:=ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).compLeftContinuous ℝ _)

def sigmaTangent (p v : Field n M) : ℝ :=
  (∑ a : Face M, p (left a)*v (left a)) - ∑ a : Face M, p (right a)*v (right a)

/-- Along one original slab record, differentiation commutes with the finite
time integral of sigma. This theorem does not differentiate a probability law. -/
theorem physical_recordS_hasDerivAt {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ Y : ThermalRecord n M T, HasDerivAt (physicalRecord hν hg hε T z) Y 0 ∧
      HasDerivAt (fun d => recordS T (microPath ν g ε d z))
        (∫ s in (0:ℝ)..(T:ℝ), sigmaTangent (microPath ν g ε 0 z s).2
          (Y (projIcc 0 (T:ℝ) T.coe_nonneg s)).2) 0 := by
  obtain ⟨Y,hY,_,_⟩ := physicalRecord_hasDerivAt hν hg hε T z
  refine ⟨Y,hY,?_⟩
  let X := physicalRecord hν hg hε T z
  let P (i : Site n M) (d : ℝ) := signal T i (X d)
  let J (i : Site n M) := signal T i Y
  have hp (i : Site n M) : HasDerivAt (P i) (J i) 0 := (signal T i).hasFDerivAt.comp_hasDerivAt 0 hY
  have hq (i : Site n M) := ((hp i).mul (hp i)).sub_const (1:SigPath T)
  have hL := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hq (left a))
  have hR := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hq (right a))
  have hs := ((hL.sub hR).const_smul (1/2:ℝ))
  have h := (endIntegral T).hasFDerivAt.comp_hasDerivAt 0 hs
  convert h using 1
  · funext d
    apply intervalIntegral.integral_congr
    intro s hmem
    rw [uIcc_of_le T.coe_nonneg] at hmem
    simp [sigma,P,X,signal,physicalRecord,projIcc_of_mem _ hmem,pow_two,div_eq_inv_mul]
  · apply intervalIntegral.integral_congr
    intro s hmem
    rw [uIcc_of_le T.coe_nonneg] at hmem
    simp [sigmaTangent,P,J,X,signal,physicalRecord,projIcc_of_mem _ hmem,
      mul_comm,←two_mul,←Finset.mul_sum]
    rw [show (2 : SigPath T) ⟨s,hmem⟩ = (2:ℝ) from rfl]
    ring

end
end SlabHeat3D
