import SlabHeat3D.WeakRegularCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open ProbabilityTheory

/-- The remaining eight angles, after selecting one of the nine
independent angles with nonzero phase derivative. -/
abbrev CollisionBase := (ℝ × ℝ) × RealTriple × RealTriple
abbrev CollisionBox := ℝ × CollisionBase

private theorem scale_width {η : ℝ} (h : 0<η) (f : ℝ → ℝ≥0∞) :
    (∫⁻ a,ENNReal.ofReal (poissonWidth η a)*f a)=
      ∫⁻ t : ℝ,cauchyPDF 0 1 t*f (η*t) := by
  have d : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun x => η*x) η Set.univ t :=
    fun t _ => (by simpa using ((hasDerivAt_id' t).const_mul η).hasDerivWithinAt (s := Set.univ))
  have inj : Function.Injective (fun x : ℝ => η*x) := mul_right_injective₀ h.ne'
  have sur : Function.Surjective (fun x : ℝ => η*x) :=
    fun x => ⟨x/η,by field_simp⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ d inj.injOn
    (fun a => ENNReal.ofReal (poissonWidth η a)*f a)
  rw [Set.image_univ,sur.range_eq,setLIntegral_univ,setLIntegral_univ] at e
  rw [e]
  apply lintegral_congr
  intro x
  rw [abs_of_pos h,←mul_assoc,←ENNReal.ofReal_mul h.le]
  congr 1
  unfold cauchyPDF cauchyPDFReal poissonWidth
  congr 1
  simp only [NNReal.coe_one,sub_zero]
  rw [show η^2+(η*x)^2=η^2*(x^2+1) by ring]
  field_simp

/-- R6 before (54), in coordinates (phase, other angles). Rescaling
the first variable keeps the full Cauchy mass. The limit is evaluation
at phase zero, with ordinary volume in the eight remaining coordinates. -/
theorem collision_poisson_slice (f : CollisionBox → ℝ) (c : Continuous f)
    (k : HasCompactSupport f) :
    Tendsto (fun η => ∫⁻ x : CollisionBox,
      ENNReal.ofReal (poissonWidth η x.1)*ENNReal.ofReal (f x)) (𝓝[>] (0:ℝ))
      (𝓝 (∫⁻ z : CollisionBase,ENNReal.ofReal (f (0,z)))) := by
  let w := cauchyPDF 0 1
  have mw : Measurable w := by unfold w cauchyPDF cauchyPDFReal; fun_prop
  have mass : (∫⁻ t,w t)=1 := lintegral_cauchyPDF_eq_one 0 one_ne_zero
  let F := fun η (x : CollisionBox) => w x.1*ENNReal.ofReal (f (η*x.1,x.2))
  have mf (η) : Measurable (F η) := (mw.comp measurable_fst).mul
    ((c.comp (show Continuous (fun x : CollisionBox => (η*x.1,x.2)) by fun_prop)).measurable.ennreal_ofReal)
  obtain ⟨M,b⟩ := k.exists_bound_of_continuous c
  let K := Prod.snd '' tsupport f
  have comp : IsCompact K := k.image continuous_snd
  let B := fun x : CollisionBox => w x.1*K.indicator (fun _ => ENNReal.ofReal M) x.2
  have fin : (∫⁻ x,B x)≠∞ := by
    rw [Measure.volume_eq_prod,lintegral_prod_symm B (by
      exact ((mw.comp measurable_fst).mul
        ((measurable_const.indicator comp.measurableSet).comp measurable_snd)).aemeasurable)]
    simp only [B]
    simp_rw [lintegral_mul_const _ mw,mass,one_mul]
    rw [lintegral_indicator_const comp.measurableSet]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top comp.measure_lt_top.ne
  have bound (η) (x : CollisionBox) : F η x≤B x := by
    apply mul_le_mul' le_rfl
    by_cases hx : x.2 ∈ K
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (b _))
    · have zero : f (η*x.1,x.2)=0 := by
        by_contra n
        exact hx ⟨_,subset_tsupport f (show (η*x.1,x.2) ∈ Function.support f from n),rfl⟩
      rw [zero,ENNReal.ofReal_zero]
      exact zero_le _
  have lim : Tendsto (fun η => ∫⁻ x,F η x) (𝓝[>] (0:ℝ)) (𝓝 (∫⁻ x,F 0 x)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence B (Eventually.of_forall mf)
      (Eventually.of_forall (fun η => Eventually.of_forall (bound η))) fin
    apply Eventually.of_forall
    intro x
    have v : Continuous (fun η : ℝ => ENNReal.ofReal (f (η*x.1,x.2))) :=
      ENNReal.continuous_ofReal.comp (c.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))
    exact ENNReal.Tendsto.const_mul (v.continuousAt.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)) (Or.inr (show w x.1≠∞ from ENNReal.ofReal_ne_top))
  have atZero : (∫⁻ x,F 0 x)=∫⁻ z : CollisionBase,ENNReal.ofReal (f (0,z)) := by
    rw [Measure.volume_eq_prod,lintegral_prod_symm _ (mf 0).aemeasurable]
    simp only [F,zero_mul]
    simp_rw [lintegral_mul_const _ mw,mass,one_mul]
  rw [atZero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with η h
  have m : Measurable (fun x : CollisionBox => ENNReal.ofReal (poissonWidth η x.1)*ENNReal.ofReal (f x)) :=
    ((poissonWidth_continuous (show 0<η from h)).measurable.comp
    (measurable_fst (α := ℝ) (β := CollisionBase))).ennreal_ofReal.mul c.measurable.ennreal_ofReal
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ (mf η).aemeasurable,
    lintegral_prod_symm _ m.aemeasurable]
  exact lintegral_congr fun z => (scale_width h (fun a => ENNReal.ofReal (f (a,z)))).symm

end
end SlabHeat3D
