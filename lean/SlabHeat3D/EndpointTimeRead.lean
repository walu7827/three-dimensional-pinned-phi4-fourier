import SlabHeat3D.EndpointReturnRead
import SlabHeat3D.EndpointSignal
import SlabHeat3D.BulkPacketDomination
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))

include scale

/-- R13 (113), integrating the two-sided action on a starting packet.
The tested matrix is exactly the bulk input of (111) at frequency η/n. -/
theorem endpoint_time_read (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hn : (∫ x,‖g x‖^2)=1) (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {r : ∀ n,Fin (n+1)} (hr : Tendsto (fun n : ℕ => ((r n).val:ℝ)/n) atTop (𝓝 X))
    (H : ScalarPolynomialData) {B : ℝ} (hb : 0≤B) (η : ℝ) :
    Tendsto (fun n => cLength (packetResidual (bulkHessian (U n) (oddTranslation H) B (η/n))
      (endpointFourier ν B η (oddSymbol (scalarPolynomial H.terms)) X k y z s)
      (slabPacket (wrappedWindow g n) ((r n,p n,s),(k:WaveCircle))))) atTop (𝓝 0) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) B)
  let F := oddSymbol (scalarPolynomial H.terms)
  let f := endpointSignal ν F X k y z s
  let v := fun n => slabPacket (wrappedWindow g n) ((r n,p n,s),(k:WaveCircle))
  let E := fun n (a : ℝ) => cLength (packetResidual
    (transportedHessian (U n) (oddTranslation H) (n*a)) (f a) (v n))
  have c : Continuous F := odd_symbol_cont (scalar_polynomial_cont _)
  have mf : Measurable f := endpoint_signal_measurable c _ _ _ _ _ _
  obtain ⟨D,d⟩ := endpoint_signal_bound c hν hx hk y z s
  have i : Integrable (fun a => portPhase η a*f a) μ := by
    apply Integrable.of_bound ((phase_cont η).measurable.mul mf).aestronglyMeasurable D
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [norm_mul,port_phase_unit,one_mul]
    exact d a ha.1.le
  obtain ⟨C,cp,b⟩ := translation_bound H
  have mE (n) : Measurable (E n) := time_residual_measurable _ _ _ mf
  have bound : ∀ᶠ n in atTop,∀ᵐ a ∂μ,‖E n a‖≤C+D := by
    filter_upwards [wrapped_unit g hn] with n un
    have unit : cLength (v n)=1 := by unfold cLength v; rw [packet_unit un,Real.sqrt_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_of_nonneg (show 0≤E n a from coeff_nonneg _)]
    exact (time_residual_bound hν (he n) (hs n) cp (b n (m n)) unit ha.1.le (f a)).trans
      (add_le_add le_rfl (d a ha.1.le))
  have lim : ∀ᵐ a ∂μ,Tendsto (fun n => E n a) atTop (𝓝 0) := by
    filter_upwards [endpoint_gap_ae (limit_mass_positive hν y z) hk hx s B,
      ae_restrict_mem measurableSet_Ioc] with a gap ha
    have t : Tendsto (fun n : ℕ => (n:ℝ)*a/n) atTop (𝓝 a) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n h
      field_simp
    exact endpoint_frame_read hν he hs scale p hy hz g hg s hk hx t
      (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) ha.1.le) _ gap hr hn H
  have L := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := E)
    (f := fun _ => (0:ℝ)) (fun _ => C+D)
    (Eventually.of_forall fun n => (mE n).aestronglyMeasurable) bound (integrable_const _) lim
  rw [integral_zero] at L
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ L
  filter_upwards [bound,eventually_gt_atTop 0] with n e np
  have q : Integrable (E n) μ := (integrable_const (C+D)).mono' (mE n).aestronglyMeasurable e
  exact bulk_residual_integral (U n) (oddTranslation H) np hb η (v n) (f := f) i q
    (Eventually.of_forall fun _ => le_rfl)

end
end SlabHeat3D
