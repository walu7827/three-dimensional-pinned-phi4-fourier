import SlabHeat3D.RayStrongContinuity
import SlabHeat3D.RayAdjoint
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => InnerProductSpace.toDual ℂ (Lp ℂ 2 (cellLaw.prod waveLaw))

/-- R13 §5 on the joint space, before projection to the symmetry space.
The backward characteristic has scaled travel time w/ℓ in X. -/
def slabVolterra (p : 0<ν) (ℓ : ℝ) (h : ℝ → H) (t : ℝ) : H :=
  ∫ w in Ioc 0 t,rayTransport p false (w/ℓ) (jointCollision p (h (t-w)))

private theorem kernel_cont (p : 0<ν) (ℓ : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    Continuous (fun q : ℝ × ℝ =>
      rayTransport p false (q.2/ℓ) (jointCollision p (h (max (q.1-q.2) 0)))) :=
  by
    have v : Continuous (fun q : ℝ × ℝ => h (max (q.1-q.2) 0)) :=
      c.comp_continuous ((continuous_fst.sub continuous_snd).max continuous_const)
        (fun q => show (0:ℝ)≤max (q.1-q.2) 0 from le_max_right _ _)
    have w := (continuous_snd.div_const ℓ).prodMk ((jointCollision p).continuous.comp v)
    simpa only [Function.comp_def] using (ray_transport_joint p false).comp w

theorem slab_volterra_integrable (p : 0<ν) (ℓ : ℝ) {h : ℝ → H}
    (c : ContinuousOn h (Ici 0)) (t : ℝ) :
    IntegrableOn (fun w => rayTransport p false (w/ℓ) (jointCollision p (h (t-w)))) (Ioc 0 t) := by
  have v := (kernel_cont p ℓ c).comp (continuous_const (y:=t) |>.prodMk continuous_id')
  apply (v.integrableOn_Ioc (a:=0) (b:=t)).congr_fun _ measurableSet_Ioc
  intro w hw
  simp [max_eq_left (sub_nonneg.mpr hw.2)]

theorem slab_volterra_cont (p : 0<ν) (ℓ : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    ContinuousOn (slabVolterra p ℓ h) (Ici 0) := by
  let F := fun t w => rayTransport p false (w/ℓ) (jointCollision p (h (max (t-w) 0)))
  have v : Continuous (fun t => ∫ w in (0:ℝ)..t,F t w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=F) (kernel_cont p ℓ c) continuous_id'
  apply v.continuousOn.congr
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_of_le (show 0≤t from ht)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  simp [F,max_eq_left (sub_nonneg.mpr hw.2)]

theorem response_pair_dual (f y : H) : responsePair f y=(D) (star f) y := by
  change _=⟪star f,y⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with x a
  rw [RCLike.inner_apply,a,Pi.star_apply,mul_comm]
  simp

theorem slab_volterra_pair (p : 0<ν) (hl : 0<ℓ) (f : C(PacketPoint,ℂ))
    {h : ℝ → H} (c : ContinuousOn h (Ici 0)) (t : ℝ) :
    (∫ w in Ioc 0 t,responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h (t-w))))=
      responsePair ((response_test_mem f).toLp _) (slabVolterra p ℓ h t) := by
  rw [response_pair_dual _ (slabVolterra _ _ _ _),slabVolterra,
    ←ContinuousLinearMap.integral_comp_comm _ (slab_volterra_integrable p ℓ c t)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  have b := div_nonneg hw.1.le hl.le
  rw [forward_class_transport p b,ray_transport_exchange p b,response_pair_dual]

end
end SlabHeat3D
