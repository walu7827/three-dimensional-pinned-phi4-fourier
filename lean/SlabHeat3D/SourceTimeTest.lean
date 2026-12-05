import SlabHeat3D.FrameEnvelope
import SlabHeat3D.SourceHitIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped ContDiff SchwartzMap FourierTransform Interval

/-- R13 before (112). The test is extended by zero off (0,ℓ B). -/
def sourceTimeTest (ℓ B : ℝ) (ψ : ℝ → ℂ) (a : ℝ) :=
  ∫ r in (ℓ*a)..(ℓ*B),ψ r

theorem source_time_smooth (ℓ B : ℝ) {ψ : ℝ → ℂ} (c : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (sourceTimeTest ℓ B ψ) := by
  let f := fun x => ∫ r in x..(ℓ*B),ψ r
  have d (x) : HasDerivAt f (-ψ x) x :=
    intervalIntegral.integral_hasDerivAt_left (c.continuous.intervalIntegrable _ _)
      (c.continuous.stronglyMeasurableAtFilter _ _) c.continuous.continuousAt
  have h : ContDiff ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv f= -ψ from funext fun x => (d x).deriv]
    exact c.neg
  exact h.comp (contDiff_const.mul contDiff_id)

theorem source_time_stop {ℓ B a : ℝ} (hl : 0<ℓ) {ψ : ℝ → ℂ}
    (s : tsupport ψ ⊆ Ioo 0 (ℓ*B)) (ha : B≤a) : sourceTimeTest ℓ B ψ a=0 := by
  rw [sourceTimeTest,intervalIntegral.integral_of_ge (mul_le_mul_of_nonneg_left ha hl.le)]
  have e : ∫ r in Ioc (ℓ*B) (ℓ*a),ψ r=0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact of_not_not fun h => (not_lt_of_ge hr.1.le) (s (subset_tsupport ψ h)).2
  rw [e,neg_zero]

theorem source_time_hits {ℓ B a : ℝ} (hl : 0<ℓ) {ψ : ℝ → ℂ}
    (s : tsupport ψ ⊆ Ioo 0 (ℓ*B)) (ha : 0≤a) :
    sourceTimeTest ℓ B ψ a=∫ r in Ioc 0 (ℓ*B),ψ r*hitBy (ℓ*a) r := by
  have h : (fun r => ψ r*hitBy (ℓ*a) r)=(Ici (ℓ*a)).indicator ψ := by
    funext r
    by_cases v : ℓ*a≤r <;> simp [hitBy,Set.indicator,v]
  rw [h,setIntegral_indicator measurableSet_Ici]
  have e : (Ioc 0 (ℓ*B) ∩ Ici (ℓ*a) : Set ℝ) =ᵐ[volume] (Ioc 0 (ℓ*B) ∩ Ioi (ℓ*a) : Set ℝ) :=
    EventuallyEq.inter (EventuallyEq.refl _ _) Ioi_ae_eq_Ici.symm
  rw [setIntegral_congr_set e,Ioc_inter_Ioi,max_eq_right (mul_nonneg hl.le ha)]
  rcases le_total a B with v|v
  · exact intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left v hl.le)
  · rw [source_time_stop hl s v,Ioc_eq_empty (not_lt_of_ge (mul_le_mul_of_nonneg_left v hl.le)),
      setIntegral_empty]

/-- The primitive is constant near zero by compact interior support.
Cut off on the negative side without changing any nonnegative time. -/
theorem source_time_extension {ℓ B : ℝ} (hl : 0<ℓ) {ψ : ℝ → ℂ}
    (c : ContDiff ℝ ∞ ψ) (s : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ k : 𝓢(ℝ,ℂ),HasCompactSupport k ∧ ∀ a : ℝ,0≤a → k a=sourceTimeTest ℓ B ψ a := by
  let b : ContDiffBump (0:ℝ) := ⟨|B|+1,|B|+2,by positivity,by linarith⟩
  have d : ContDiff ℝ ∞ (fun t => (b t:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have h : HasCompactSupport (fun t => (b t:ℂ)) :=
    b.hasCompactSupport.comp_left (g:=Complex.ofReal) Complex.ofReal_zero
  have v := h.mul_right (f':=sourceTimeTest ℓ B ψ)
  refine ⟨v.toSchwartzMap (d.mul (source_time_smooth ℓ B c)),v,?_⟩
  intro a ha
  change (b a:ℂ)*sourceTimeTest ℓ B ψ a=_
  rcases le_total a B with u|u
  · have m : a ∈ Metric.closedBall (0:ℝ) b.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ha]
      change a≤|B|+1
      linarith [le_abs_self B]
    rw [b.one_of_mem_closedBall m,Complex.ofReal_one,one_mul]
  · rw [source_time_stop hl s u,mul_zero]

end
end SlabHeat3D
