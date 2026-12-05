import SlabHeat3D.LagMeasurable
import SlabHeat3D.LagRoom
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

set_option synthInstance.maxHeartbeats 200000

private theorem lag_add (p : 0<ν) (ℓ : ℝ) (s : Bool) (f g : ParityTimeSpace T) (w : ℝ) :
    lagSection p ℓ s (f+g) w=lagSection p ℓ s f w+lagSection p ℓ s g w := by
  apply Lp.ext
  filter_upwards [lag_section_ae p ℓ s (f+g) w,lag_section_ae p ℓ s f w,lag_section_ae p ℓ s g w,
    Lp.coeFn_add (lagSection p ℓ s f w) (lagSection p ℓ s g w),
    window_shift_ae (Lp.coeFn_add f g) (lagOffset s w)] with t a b c e v
  rw [a,e,Pi.add_apply,b,c]
  by_cases h : t+lagOffset s w ∈ Ioc 0 T
  · simp only [lagValue,timeExtend,indicator_of_mem h,v h,Pi.add_apply,map_add]
  · simp [lagValue,timeExtend,h]

private theorem cut_scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : Set ℝ} {x : ℝ} {f g : ℝ → X} {z : ℂ} (e : x ∈ A → f x=z • g x) :
    A.indicator f x=z • A.indicator g x := by
  by_cases h : x ∈ A
  · rw [indicator_of_mem h,indicator_of_mem h,e h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

private theorem lag_smul (p : 0<ν) (ℓ : ℝ) (s : Bool) (z : ℂ) (f : ParityTimeSpace T) (w : ℝ) :
    lagSection p ℓ s (z • f) w=z • lagSection p ℓ s f w := by
  apply Lp.ext
  filter_upwards [lag_section_ae p ℓ s (z • f) w,lag_section_ae p ℓ s f w,
    Lp.coeFn_smul z (lagSection p ℓ s f w),window_shift_ae (Lp.coeFn_smul z f) (lagOffset s w)]
    with t a b e v
  have u : timeExtend (z • f) (t+lagOffset s w)=z • timeExtend f (t+lagOffset s w) :=
    cut_scale (f:=⇑(z • f)) (g:=⇑f) (z:=z) v
  refine a.trans (Eq.trans ?_ e.symm)
  change timeFlight p ℓ s w (timeExtend (z • f) (t+lagOffset s w))=z • lagSection p ℓ s f w t
  exact (congrArg (timeFlight p ℓ s w) u).trans
    ((map_smul (timeFlight p ℓ s w) z _).trans (congrArg (fun x : slabParity => z • x) b.symm))

/-- R13 (116) and (118) on all of Y. Integrate translated vectors,
so no choice of pointwise values at exceptional times enters the operator. -/
def timeVolterra (p : 0<ν) (ℓ T : ℝ) (s : Bool) : ParityTimeSpace T →L[ℂ] ParityTimeSpace T :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ w in Ioc 0 T,lagSection p ℓ s f w
      map_add' := fun f g => by
        simp_rw [lag_add]
        exact integral_add (lag_section_integrable p ℓ s f) (lag_section_integrable p ℓ s g)
      map_smul' := fun z f => by
        let L : ParityTimeSpace T →L[ℂ] ParityTimeSpace T := z • ContinuousLinearMap.id ℂ (ParityTimeSpace T)
        refine Eq.trans ?_ (L.integral_comp_comm (𝕜:=ℂ) (lag_section_integrable p ℓ s f))
        exact integral_congr_ae (ae_of_all _ (lag_smul p ℓ s z f)) }
    (volume.real (Ioc (0:ℝ) T)*‖jointCollision p‖) (fun f => by
      change ‖∫ w in Ioc 0 T,lagSection p ℓ s f w‖ ≤ _
      refine (norm_integral_le_of_norm_le (integrable_const (‖jointCollision p‖*‖f‖))
        (ae_of_all _ (lag_section_bound p ℓ s f))).trans_eq ?_
      rw [setIntegral_const,smul_eq_mul,mul_assoc])

theorem time_volterra_apply (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    timeVolterra p ℓ T s f=∫ w in Ioc 0 T,lagSection p ℓ s f w := rfl

end
end SlabHeat3D
