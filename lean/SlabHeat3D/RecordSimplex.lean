import SlabHeat3D.QuadraticKernel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "Time" => ℝ × ℝ × ℝ
local notation "base" => Measure.prod (volume : Measure ℝ) outerTimes

/-- R1, (u,a,b) ↦ (s,a,b) with s=u+a+b. -/
def recordShear : Time ≃ᵐ Time where
  toFun z := (z.1+(z.2.1+z.2.2),z.2)
  invFun z := (z.1-(z.2.1+z.2.2),z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

theorem record_shear_preserving :
    MeasurePreserving recordShear base base := by
  letI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  have h : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2+(z.1.1+z.1.2)))
      (outerTimes.prod volume) (outerTimes.prod volume) :=
    (MeasurePreserving.id outerTimes).skew_product (g:=fun p t => t+(p.1+p.2))
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun p => (measurePreserving_add_right volume (p.1+p.2)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

def simplexSlice (f : Time → ℂ) (s : ℝ) :=
  ∫ p : ℝ × ℝ,if p.1+p.2<s then f (s-(p.1+p.2),p) else 0 ∂outerTimes

def simplexWeight (t : ℝ) (f : Time → ℂ) (z : Time) :=
  ((1-z.1/t:ℝ):ℂ)*(if z.2.1+z.2.2<z.1 then f (z.1-(z.2.1+z.2.2),z.2) else 0)

private theorem shear_weight {t : ℝ} (ht : 0<t) (f : Time → ℂ) (z : Time)
    (ha : 0<z.2.1) (hb : 0<z.2.2) :
    let A := Set.Ioc 0 t ×ˢ (Set.univ : Set (ℝ × ℝ))
    A.indicator (fun w => recordTimeWeight t w*f w) (recordShear.symm z)=
      A.indicator (simplexWeight t f) z := by
  intro A
  simp only [A,Set.indicator,Set.mem_prod,Set.mem_Ioc,Set.mem_univ,and_true,
    recordShear,MeasurableEquiv.coe_mk,MeasurableEquiv.symm_mk,
    Equiv.coe_fn_symm_mk,recordTimeWeight,recordTent,sub_add_cancel,simplexWeight]
  by_cases h : z.2.1+z.2.2<z.1
  · have p : 0<z.1 := by linarith
    rw [abs_of_pos p,if_pos h]
    by_cases q : z.1≤t
    · have u : z.1/t≤1 := (div_le_one ht).2 q
      rw [max_eq_right (sub_nonneg.mpr u),if_pos ⟨by linarith,by linarith⟩,
        if_pos ⟨p,q⟩]
    · have u : 1≤z.1/t := (one_le_div ht).2 (by linarith)
      rw [max_eq_left (sub_nonpos.mpr u),if_neg (not_and_of_not_right _ q)]
      simp
  · rw [if_neg h,if_neg (not_and_of_not_left _ (not_lt.mpr (by linarith)))]
    simp

theorem record_simplex_integral {t : ℝ} (ht : 0<t) (f : Time → ℂ)
    (i : Integrable (fun z => recordTimeWeight t z*f z) (quarticTimes t)) :
    IntervalIntegrable (fun s => ((1-s/t:ℝ):ℂ)*simplexSlice f s) volume 0 t ∧
    (∫ s in (0:ℝ)..t,((1-s/t:ℝ):ℂ)*simplexSlice f s)=
      ∫ z,recordTimeWeight t z*f z ∂quarticTimes t := by
  letI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  let A := Set.Ioc 0 t ×ˢ (Set.univ : Set (ℝ × ℝ))
  have m : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have r : quarticTimes t=(base).restrict A := by
    unfold A
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    rfl
  let g := fun z => recordTimeWeight t z*f z
  have y : Integrable (A.indicator g) base :=
    (integrable_indicator_iff m).2 (by unfold IntegrableOn; rw [←r]; exact i)
  have h := MeasurePreserving.symm recordShear record_shear_preserving
  have p : ∀ᵐ z ∂outerTimes,0<z.1 ∧ 0<z.2 := by
    unfold outerTimes positiveTimes
    have q := ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
    exact (Measure.quasiMeasurePreserving_fst.ae q).and (Measure.quasiMeasurePreserving_snd.ae q)
  have e : (A.indicator g) ∘ recordShear.symm=ᵐ[base] A.indicator (simplexWeight t f) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae p] with z hz
    exact shear_weight ht f z hz.1 hz.2
  have j : Integrable (simplexWeight t f) (quarticTimes t) := by
    rw [r]
    exact (integrable_indicator_iff m).1 ((h.integrable_comp_of_integrable y).congr e)
  have eq : (∫ z,simplexWeight t f z ∂quarticTimes t)=∫ z,g z ∂quarticTimes t := by
    rw [r,←integral_indicator m,←integral_indicator m,←integral_congr_ae e]
    exact h.integral_comp' _
  have a (s : ℝ) : ((1-s/t:ℝ):ℂ)*simplexSlice f s=
      ∫ p,simplexWeight t f (s,p) ∂outerTimes := by
    simp only [simplexSlice,simplexWeight,integral_const_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,intervalIntegral.integral_of_le ht.le]
  simp_rw [a]
  unfold quarticTimes at j eq
  exact ⟨j.integral_prod_left,(integral_prod _ j).symm.trans eq⟩

end
end SlabHeat3D
