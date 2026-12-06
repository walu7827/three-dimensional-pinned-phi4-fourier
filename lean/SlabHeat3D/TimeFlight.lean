import SlabHeat3D.PhysicalFaceWeak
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

/-- The two spatial factors in (116) and (118). The projection is redundant
at physical lags, as shown below. It gives a map into the exact parity space. -/
def timeFlight (p : 0<ν) (ℓ : ℝ) (back : Bool) (w : ℝ) : slabParity →L[ℂ] slabParity :=
  slabParity.orthogonalProjection.comp ((if back then
    (jointCollision p).comp (rayTransport p true (w/ℓ)) else
    (rayTransport p false (w/ℓ)).comp (jointCollision p)).comp slabParity.subtypeL)

theorem time_flight_cont (p : 0<ν) (ℓ : ℝ) (s : Bool) :
    Continuous (fun q : ℝ × slabParity => timeFlight p ℓ s q.1 q.2) := by
  have v : Continuous (fun q : ℝ × slabParity => (q.2 : H)) :=
    continuous_subtype_val.comp continuous_snd
  have d : Continuous (fun q : ℝ × slabParity => q.1/ℓ) := continuous_fst.div_const ℓ
  cases s
  · change Continuous (fun q : ℝ × slabParity => slabParity.orthogonalProjection (rayTransport p false (q.1/ℓ) (jointCollision p q.2)))
    have a := (jointCollision p).continuous.comp v
    have b := (ray_transport_joint p false).comp (d.prodMk a)
    have c := slabParity.orthogonalProjection.continuous.comp b
    exact c
  · change Continuous (fun q : ℝ × slabParity => slabParity.orthogonalProjection (jointCollision p (rayTransport p true (q.1/ℓ) q.2)))
    have b := (ray_transport_joint p true).comp (d.prodMk v)
    have a := (jointCollision p).continuous.comp b
    have c := slabParity.orthogonalProjection.continuous.comp a
    exact c

theorem time_flight_bound (p : 0<ν) (ℓ : ℝ) (s : Bool) (w : ℝ) (f : slabParity) :
    ‖timeFlight p ℓ s w f‖ ≤ ‖jointCollision p‖*‖f‖ := by
  have r (g : H) : ‖rayTransport p s (w/ℓ) g‖ ≤ ‖g‖ :=
    ((rayTransport p s _).le_opNorm g).trans
      ((mul_le_mul_of_nonneg_right (ray_transport_norm p s _) (norm_nonneg g)).trans_eq (one_mul _))
  refine (slabParity.norm_orthogonalProjection_apply_le _).trans ?_
  cases s
  · exact (r _).trans ((jointCollision p).le_opNorm _)
  · exact ((jointCollision p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (r _) (norm_nonneg _))

theorem time_flight_forward (p : 0<ν) (hl : 0<ℓ) {w : ℝ} (hw : 0≤w) (f : slabParity) :
    (timeFlight p ℓ false w f : H)=rayTransport p false (w/ℓ) (jointCollision p f) := by
  change slabParity.starProjection (rayTransport p false _ (jointCollision p f))=_
  rw [project_transport p false (div_nonneg hw hl.le),project_collision,
    Submodule.starProjection_eq_self_iff.mpr f.property]

theorem time_flight_backward (p : 0<ν) (hl : 0<ℓ) {w : ℝ} (hw : 0≤w) (f : slabParity) :
    (timeFlight p ℓ true w f : H)=jointCollision p (rayTransport p true (w/ℓ) f) := by
  change slabParity.starProjection (jointCollision p (rayTransport p true _ f))=_
  rw [project_collision,project_transport p true (div_nonneg hw hl.le),
    Submodule.starProjection_eq_self_iff.mpr f.property]

theorem time_flight_pair (p : 0<ν) (hl : 0<ℓ) {w : ℝ} (hw : 0≤w) (f g : slabParity) :
    responsePair (timeFlight p ℓ true w f) g=responsePair f (timeFlight p ℓ false w g) := by
  rw [time_flight_forward p hl hw,time_flight_backward p hl hw,joint_collision_exchange,
    ray_transport_exchange p (div_nonneg hw hl.le)]

end
end SlabHeat3D
