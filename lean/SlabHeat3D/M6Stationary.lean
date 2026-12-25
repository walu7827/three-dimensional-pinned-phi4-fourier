import SlabHeat3D.M6Field

/-! # M6, R27 §4 (K3): the stationary state

`h^c=h^f-\mathcal R\hat G` at every point. For `α>‖A‖` it is `Re(α\hat h)` almost everywhere,
so `\hat G=𝔄h^c`. On every admissible fiber it is a primitive with
`ℓ^{-1}v∂_Xh^c=-\hat G-αh^c`. At the incoming wall `h^c=R\,h^c(ϑk)+(1-R)t_w`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal InnerProductSpace
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
variable {ν ℓ α : ℝ} (p : 0<ν)

/-- **The stationary state** `h^c=h^f-\mathcal R\hat G`, at every point. -/
def statSol (p : 0<ν) (ℓ α : ℝ) (x : PacketPoint) : ℝ :=
  freeStat ν ℓ α x-rayInt ν ℓ α (fieldLaplace p ℓ α) x

/-- Its normal derivative `D=(ℓ/v)(-\hat G-αh^c)`, at every point. -/
def statDer (p : 0<ν) (ℓ α : ℝ) (x : PacketPoint) : ℝ :=
  ℓ/normalVelocity ν x.2*(-fieldLaplace p ℓ α x-α*statSol p ℓ α x)

/-! ### Measurability -/

theorem free_stat_meas (p : 0<ν) : Measurable (freeStat ν ℓ α) := by
  have m : Measurable (fun q : PacketPoint × ℝ =>
      Real.exp (-α*q.2)*(zeroCollisionStep ν ℓ (ℓ*q.1.1) q.2 q.1.2).re) :=
    (Real.measurable_exp.comp (measurable_snd.const_mul _)).mul
      (Complex.measurable_re.comp ((zero_collision_meas p ℓ).comp (measurable_snd.prodMk measurable_fst)))
  have := (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
  exact this.const_mul α

theorem ray_int_meas {G : PacketPoint → ℝ} (hm : Measurable G) : Measurable (rayInt ν ℓ α G) :=
  ((ray_integrand_meas (ν:=ν) (ℓ:=ℓ) (α:=α) hm).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi (0:ℝ)))).measurable

theorem stat_sol_meas : Measurable (statSol p ℓ α) :=
  (free_stat_meas p).sub (ray_int_meas (field_laplace_meas p))

theorem stat_der_meas : Measurable (statDer p ℓ α) :=
  (measurable_const.div ((normal_velocity_measurable ν).comp measurable_snd)).mul
    ((field_laplace_meas p).neg.sub ((stat_sol_meas p).const_mul α))

/-! ### `h^c=Re(α\hat h)` -/

/-- `Re Ûz=\mathcal R(Re z)`. -/
theorem ray_real_part (hl : 0<ℓ) (hα : 0<α) (z : H) {G : PacketPoint → ℝ} (hm : Measurable G)
    (hG : ⇑(realPart z) =ᵐ[μ] G) :
    ⇑(realPart (rayLaplace p ℓ hα z)) =ᵐ[μ] rayInt ν ℓ α G := by
  have A := ray_laplace_real p hl hα hm (realEmbed (realPart z))
    (by filter_upwards [real_embed_ae (realPart z), hG] with x a b; rw [a, b])
  have B := ray_laplace_real p hl hα (Lp.stronglyMeasurable (imagPart z)).measurable
    (realEmbed (imagPart z)) (real_embed_ae _)
  have dz := congrArg (rayLaplace p ℓ hα) (complex_decompose z)
  rw [map_add, map_smul] at dz
  rw [dz]
  filter_upwards [real_part_ae (rayLaplace p ℓ hα (realEmbed (realPart z))+
      Complex.I • rayLaplace p ℓ hα (realEmbed (imagPart z))),
    Lp.coeFn_add (rayLaplace p ℓ hα (realEmbed (realPart z)))
      (Complex.I • rayLaplace p ℓ hα (realEmbed (imagPart z))),
    Lp.coeFn_smul Complex.I (rayLaplace p ℓ hα (realEmbed (imagPart z))), A, B] with x a b c d e
  rw [a, b, Pi.add_apply, c, Pi.smul_apply, d, e, smul_eq_mul]
  simp

/-- **`h^c=Re(α\hat h)` almost everywhere.** -/
theorem stat_sol_ae (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    ⇑(realPart ((α:ℂ) • drivenLaplace p ℓ α)) =ᵐ[μ] statSol p ℓ α := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  have e := driven_laplace_eq p hl hα
  have e2 : (α:ℂ) • drivenLaplace p ℓ α=(α:ℂ) • freeLaplace ν ℓ α-
      rayLaplace p ℓ hα0 ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α)) := by
    conv_lhs => rw [e]
    rw [smul_sub, map_smul]
  rw [e2, map_sub]
  have R := ray_real_part p hl hα0 ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α))
    (field_laplace_meas p) (field_laplace_ae p hl hα)
  filter_upwards [Lp.coeFn_sub (realPart ((α:ℂ) • freeLaplace ν ℓ α))
      (realPart (rayLaplace p ℓ hα0 ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α)))),
    free_stat_ae p hl hα0, R] with x a b c
  rw [a, Pi.sub_apply, b, c]; rfl

theorem stat_sol_memLp (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) : MemLp (statSol p ℓ α) 2 μ :=
  (Lp.memLp _).ae_eq (stat_sol_ae p hl hα)

theorem field_laplace_memLp (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    MemLp (fieldLaplace p ℓ α) 2 μ :=
  (Lp.memLp _).ae_eq (field_laplace_ae p hl hα)

/-- **`\hat G=𝔄h^c`.** -/
theorem field_collision (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    (field_laplace_memLp p hl hα).toLp _=realCollision p ((stat_sol_memLp p hl hα).toLp _) := by
  have e1 : (field_laplace_memLp p hl hα).toLp _=realPart ((α:ℂ) • jointCollision p (drivenLaplace p ℓ α)) :=
    Lp.ext ((field_laplace_memLp p hl hα).coeFn_toLp.trans (field_laplace_ae p hl hα).symm)
  have e2 : (stat_sol_memLp p hl hα).toLp _=realPart ((α:ℂ) • drivenLaplace p ℓ α) :=
    Lp.ext ((stat_sol_memLp p hl hα).coeFn_toLp.trans (stat_sol_ae p hl hα).symm)
  rw [e1, e2, ← map_smul, real_part_collision]

/-! ### The fiber structure -/

theorem first_span_self (w : Bool) : firstSpan w (wallPos w)=0 := by
  cases w <;> simp [firstSpan, wallPos]

theorem fiber_hit_wall (k : ℝ) (y z : WaveCircle) :
    fiberHit ν ℓ k (wallPos (firstWall false k)) y z=0 := by
  simp [fiberHit, fiberSpan, first_span_self]

theorem leg_int_wall (G : PacketPoint → ℝ) (k : ℝ) (y z : WaveCircle) :
    legInt ν ℓ α G k (wallPos (firstWall false k)) y z=0 := by
  simp [legInt, fiber_hit_wall]

include p in
/-- On a fiber, `h^c` is a primitive of `D`. -/
theorem stat_fiber_k (hl : 0<ℓ) (hα : 0<α) {k : ℝ} {y z : WaveCircle} (hk : Real.sin k≠0)
    (hG : IntegrableOn (fun Y => fieldLaplace p ℓ α (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α (fieldLaplace p ℓ α) (fiberReturn k y z)) (Ioi 0)) :
    IntegrableOn (fun Y => statDer p ℓ α (Y,(k:WaveCircle),y,z)) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, statSol p ℓ α (X,(k:WaveCircle),y,z)=statSol p ℓ α (0,(k:WaveCircle),y,z)+
      ∫ Y in Ioc 0 X, statDer p ℓ α (Y,(k:WaveCircle),y,z) := by
  have hu : ∀ X ∈ Icc (0:ℝ) 1, (fun X => -statSol p ℓ α (X,(k:WaveCircle),y,z)) X=
      legInt ν ℓ α (fieldLaplace p ℓ α) k X y z+Real.exp (-α*fiberHit ν ℓ k X y z)*
        (fiberRefl ν k y z*rayInt ν ℓ α (fieldLaplace p ℓ α) (fiberReturn k y z)-
          (fiberRefl ν k y z*freeStat ν ℓ α (fiberReturn k y z)+
            impactWeight (limitingNormalMass ν y z) k false 0)) := by
    intro X hX
    simp only [statSol]
    rw [free_stat_split p hl hα hk hX, ray_int_split p hl hk hX hG h2]; ring
  obtain ⟨i, e⟩ := leg_primitive p hl hk hG _ hu
  have ed : ∀ Y, statDer p ℓ α (Y,(k:WaveCircle),y,z)=
      -(ℓ/normalVelocity ν ((k:WaveCircle),y,z)*(fieldLaplace p ℓ α (Y,(k:WaveCircle),y,z)-
        α*(fun X => -statSol p ℓ α (X,(k:WaveCircle),y,z)) Y)) := by
    intro Y; simp only [statDer]; ring
  refine ⟨IntegrableOn.congr_fun i.neg (fun Y _ => (ed Y).symm) measurableSet_Ioc, fun X hX => ?_⟩
  have := e X hX
  simp only at this
  rw [setIntegral_congr_fun measurableSet_Ioc (fun Y _ => ed Y), integral_neg]
  linarith

include p in
/-- **The incoming wall condition** `h^c=R\,h^c(\text{wall},ϑk)+m_0`. -/
theorem stat_incoming_k (hl : 0<ℓ) (hα : 0<α) {k : ℝ} {y z : WaveCircle} (hk : Real.sin k≠0)
    (hG : IntegrableOn (fun Y => fieldLaplace p ℓ α (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α (fieldLaplace p ℓ α) (fiberReturn k y z)) (Ioi 0)) :
    statSol p ℓ α (wallPos (firstWall false k),(k:WaveCircle),y,z)=
      fiberRefl ν k y z*statSol p ℓ α (fiberReturn k y z)+
        impactWeight (limitingNormalMass ν y z) k false 0 := by
  have hX := wall_pos_mem (firstWall false k)
  simp only [statSol]
  rw [free_stat_split p hl hα hk hX, ray_int_split p hl hk hX hG h2, leg_int_wall, fiber_hit_wall]
  simp only [mul_zero, Real.exp_zero, one_mul, zero_add]; ring

/-- An admissible wave: nongrazing, `\hat G` integrable on the fiber, the wall return
integrable. -/
def statAdmissible (p : 0<ν) (ℓ α : ℝ) (w : SlabWave) : Prop :=
  Real.sin (normalAngle w.1)≠0 ∧
    IntegrableOn (fun Y => fieldLaplace p ℓ α (Y,((normalAngle w.1:ℝ):WaveCircle),w.2.1,w.2.2)) (Ioc 0 1) ∧
    IntegrableOn (rayIntegrand ν ℓ α (fieldLaplace p ℓ α) (fiberReturn (normalAngle w.1) w.2.1 w.2.2)) (Ioi 0)

theorem stat_admissible_ae (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) :
    ∀ᵐ w ∂waveLaw, statAdmissible p ℓ α w ∧ statAdmissible p ℓ α (reflectNormal w) := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  have A := ray_fiber_ae p hl hα0 (field_laplace_meas p)
    ((field_laplace_memLp p hl hα).integrable one_le_two)
  have B := (axis_wave_law none).quasiMeasurePreserving.ae A
  filter_upwards [A, B] with w a b
  exact ⟨a, b⟩

theorem wave_eta (w : SlabWave) : w=(((normalAngle w.1:ℝ):WaveCircle),w.2.1,w.2.2) := by
  rw [normal_angle_coe]

theorem fiber_return_eq (w : SlabWave) :
    fiberReturn (normalAngle w.1) w.2.1 w.2.2=
      (wallPos (firstWall false (normalAngle w.1)),reflectNormal w) := by
  simp only [fiberReturn, reflectNormal, AddCircle.coe_neg, normal_angle_coe]

include p in
/-- `h^c` is a primitive of `D` on every admissible fiber. -/
theorem stat_fiber (hl : 0<ℓ) (hα : 0<α) {w : SlabWave} (hw : statAdmissible p ℓ α w) :
    IntegrableOn (fun Y => statDer p ℓ α (Y,w)) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, statSol p ℓ α (X,w)=statSol p ℓ α (0,w)+∫ Y in Ioc 0 X, statDer p ℓ α (Y,w) := by
  have h := stat_fiber_k p hl hα hw.1 hw.2.1 hw.2.2
  rw [← wave_eta] at h
  exact h

include p in
/-- The incoming wall condition on an admissible fiber. -/
theorem stat_incoming (hl : 0<ℓ) (hα : 0<α) {w : SlabWave} (hw : statAdmissible p ℓ α w) :
    statSol p ℓ α (wallPos (firstWall false (normalAngle w.1)),w)=
      exitReflection ν w*statSol p ℓ α (wallPos (firstWall false (normalAngle w.1)),reflectNormal w)+
        impactSignR (firstWall false (normalAngle w.1))*((1-exitReflection ν w)/2) := by
  have h := stat_incoming_k p hl hα hw.1 hw.2.1 hw.2.2
  rw [fiber_return_eq, ← wave_eta] at h
  rw [h]
  simp [impactWeight, imageWall, fiberRefl, exitReflection]

end
end SlabHeat3D
