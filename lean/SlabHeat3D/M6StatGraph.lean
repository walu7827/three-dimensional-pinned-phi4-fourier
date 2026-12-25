import SlabHeat3D.M6Stationary
import SlabHeat3D.M6Primal

/-! # M6, R27 §4: the even and odd parts of the stationary state

`E=(h^c+ϑh^c)/2` is a state of the graph space and `O=(h^c-ϑh^c)/2` a primitive state.
They satisfy the hypotheses of `primal_minimum`, so `min\\mathcal D_α=J(E)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal InnerProductSpace
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
variable {ν ℓ α : ℝ} (p : 0<ν)

/-- `ϑ(X,k)=(X,ϑk)`. -/
def thetaPt (x : PacketPoint) : PacketPoint := (x.1,reflectNormal x.2)

theorem theta_theta (x : PacketPoint) : thetaPt (thetaPt x)=x := by
  simp [thetaPt, reflectNormal]

theorem reflect_twice (w : SlabWave) : reflectNormal (reflectNormal w)=w := by
  simp [reflectNormal]

def evenOf (f : PacketPoint → ℝ) (x : PacketPoint) : ℝ := 1/2*(f x+f (thetaPt x))
def oddOf (f : PacketPoint → ℝ) (x : PacketPoint) : ℝ := 1/2*(f x-f (thetaPt x))

/-! ### The normal reflection of the coefficients -/

theorem reflect_angle_trig (w : SlabWave) :
    Real.sin (normalAngle (reflectNormal w).1)=-Real.sin (normalAngle w.1) ∧
      Real.cos (normalAngle (reflectNormal w).1)=Real.cos (normalAngle w.1) := by
  have e : (reflectNormal w).1=((-normalAngle w.1:ℝ):WaveCircle) := by
    simp only [reflectNormal, AddCircle.coe_neg, normal_angle_coe]
  rw [e, (normal_angle_trig _).1, (normal_angle_trig _).2, Real.sin_neg, Real.cos_neg]
  exact ⟨rfl, rfl⟩

theorem velocity_reflect (w : SlabWave) : normalVelocity ν (reflectNormal w)=-normalVelocity ν w := by
  unfold normalVelocity bandFrequency
  rw [(reflect_angle_trig w).1, (reflect_angle_trig w).2]
  simp only [reflectNormal]; ring

theorem reflection_reflect (w : SlabWave) : exitReflection ν (reflectNormal w)=exitReflection ν w := by
  unfold exitReflection wallReflectivity bandFrequency
  rw [(reflect_angle_trig w).1, (reflect_angle_trig w).2, abs_neg]
  simp only [reflectNormal]

theorem speed_reflect (w : SlabWave) : exitSpeed ν (reflectNormal w)=exitSpeed ν w := by
  unfold exitSpeed normalTravel bandFrequency
  rw [(reflect_angle_trig w).1, (reflect_angle_trig w).2, abs_neg]
  simp only [reflectNormal]

theorem weight_reflect (w : SlabWave) : slabWeight ν (reflectNormal w)=slabWeight ν w := by
  unfold slabWeight; rw [speed_reflect, reflection_reflect]

include p in
theorem velocity_regular : ∀ᵐ x ∂μ, normalVelocity ν x.2≠0 := by
  have := (Measure.quasiMeasurePreserving_snd :
    Measure.QuasiMeasurePreserving Prod.snd (cellLaw.prod waveLaw) waveLaw).ae exit_wave_regular
  filter_upwards [this] with x hx
  unfold normalVelocity
  exact div_ne_zero hx (band_frequency_pos (limit_mass_positive p _ _) _).ne'

/-! ### `vD=ℓΦ` -/

/-- `Φ=-\\hat G-αh^c`. -/
def statFlux (p : 0<ν) (ℓ α : ℝ) (x : PacketPoint) : ℝ :=
  -fieldLaplace p ℓ α x-α*statSol p ℓ α x

theorem vel_der_ae : (fun x => normalVelocity ν x.2*statDer p ℓ α x) =ᵐ[μ]
    fun x => ℓ*statFlux p ℓ α x := by
  filter_upwards [velocity_regular p] with x hx
  simp only [statDer, statFlux]; field_simp

theorem stat_flux_memLp (hl : 0<ℓ) (hα : ‖jointCollision p‖<α) : MemLp (statFlux p ℓ α) 2 μ :=
  (field_laplace_memLp p hl hα).neg.sub ((stat_sol_memLp p hl hα).const_mul α)

theorem theta_memLp {f : PacketPoint → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x => f (thetaPt x)) 2 μ :=
  hf.comp_measurePreserving normal_point_law

theorem theta_meas : Measurable thetaPt := normal_point_law.measurable

theorem vel_even_ae : (fun x => normalVelocity ν x.2*evenOf (statDer p ℓ α) x) =ᵐ[μ]
    fun x => 1/2*(ℓ*statFlux p ℓ α x-ℓ*statFlux p ℓ α (thetaPt x)) := by
  filter_upwards [vel_der_ae p, normal_point_law.quasiMeasurePreserving.ae (vel_der_ae p)] with x a b
  have b' : normalVelocity ν (thetaPt x).2*statDer p ℓ α (thetaPt x)=ℓ*statFlux p ℓ α (thetaPt x) := b
  have ev : normalVelocity ν (thetaPt x).2=-normalVelocity ν x.2 := velocity_reflect x.2
  rw [ev] at b'
  simp only [evenOf]; linear_combination (1/2)*a-(1/2)*b'

theorem vel_odd_ae : (fun x => normalVelocity ν x.2*oddOf (statDer p ℓ α) x) =ᵐ[μ]
    fun x => 1/2*(ℓ*statFlux p ℓ α x+ℓ*statFlux p ℓ α (thetaPt x)) := by
  filter_upwards [vel_der_ae p, normal_point_law.quasiMeasurePreserving.ae (vel_der_ae p)] with x a b
  have b' : normalVelocity ν (thetaPt x).2*statDer p ℓ α (thetaPt x)=ℓ*statFlux p ℓ α (thetaPt x) := b
  have ev : normalVelocity ν (thetaPt x).2=-normalVelocity ν x.2 := velocity_reflect x.2
  rw [ev] at b'
  simp only [oddOf]; linear_combination (1/2)*a+(1/2)*b'

/-! ### The two states -/

variable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α)
include hl hα

theorem stat_fiber_pair : ∀ᵐ w ∂waveLaw,
    (IntegrableOn (fun Y => statDer p ℓ α (Y,w)) (Ioc 0 1) ∧
      ∀ X ∈ Icc (0:ℝ) 1, statSol p ℓ α (X,w)=statSol p ℓ α (0,w)+∫ Y in Ioc 0 X, statDer p ℓ α (Y,w)) ∧
    (IntegrableOn (fun Y => statDer p ℓ α (Y,reflectNormal w)) (Ioc 0 1) ∧
      ∀ X ∈ Icc (0:ℝ) 1, statSol p ℓ α (X,reflectNormal w)=statSol p ℓ α (0,reflectNormal w)+
        ∫ Y in Ioc 0 X, statDer p ℓ α (Y,reflectNormal w)) := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  filter_upwards [stat_admissible_ae p hl hα] with w h
  exact ⟨stat_fiber p hl hα0 h.1, stat_fiber p hl hα0 h.2⟩

/-- **The even part `E` of the stationary state.** -/
def evenState : GraphState ν where
  e := evenOf (statSol p ℓ α)
  d := evenOf (statDer p ℓ α)
  e0 := fun k => evenOf (statSol p ℓ α) (0,k)
  e_mem := ((stat_sol_memLp p hl hα).add (theta_memLp (stat_sol_memLp p hl hα))).const_mul (1/2)
  d_meas := ((stat_der_meas p).add ((stat_der_meas p).comp theta_meas)).const_mul _
  e0_meas := (((stat_sol_meas p).add ((stat_sol_meas p).comp theta_meas)).const_mul _).comp
    (measurable_const.prodMk measurable_id)
  vd_mem := ((((stat_flux_memLp p hl hα).const_mul ℓ).sub
    (theta_memLp ((stat_flux_memLp p hl hα).const_mul ℓ))).const_mul (1/2)).ae_eq (vel_even_ae p).symm
  fiber := by
    filter_upwards [stat_fiber_pair p hl hα] with w ⟨⟨i1, f1⟩, ⟨i2, f2⟩⟩
    refine ⟨(i1.add i2).const_mul (1/2), fun X hX => ?_⟩
    show 1/2*(statSol p ℓ α (X,w)+statSol p ℓ α (X,reflectNormal w))=
      1/2*(statSol p ℓ α (0,w)+statSol p ℓ α (0,reflectNormal w))+
        ∫ Y in Ioc 0 X, 1/2*(statDer p ℓ α (Y,w)+statDer p ℓ α (Y,reflectNormal w))
    have s : Ioc (0:ℝ) X ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hX.2
    rw [integral_const_mul, integral_add (i1.mono_set s) (i2.mono_set s), f1 X hX, f2 X hX]; ring
  even := Eventually.of_forall fun x => by
    show 1/2*(statSol p ℓ α (thetaPt x)+statSol p ℓ α (thetaPt (thetaPt x)))=
      1/2*(statSol p ℓ α x+statSol p ℓ α (thetaPt x))
    rw [theta_theta]; ring

/-- **The odd part `O` of the stationary state.** -/
def oddState : PrimitiveState ν where
  e := oddOf (statSol p ℓ α)
  d := oddOf (statDer p ℓ α)
  e0 := fun k => oddOf (statSol p ℓ α) (0,k)
  e_mem := ((stat_sol_memLp p hl hα).sub (theta_memLp (stat_sol_memLp p hl hα))).const_mul (1/2)
  d_meas := ((stat_der_meas p).sub ((stat_der_meas p).comp theta_meas)).const_mul _
  e0_meas := (((stat_sol_meas p).sub ((stat_sol_meas p).comp theta_meas)).const_mul _).comp
    (measurable_const.prodMk measurable_id)
  vd_mem := ((((stat_flux_memLp p hl hα).const_mul ℓ).add
    (theta_memLp ((stat_flux_memLp p hl hα).const_mul ℓ))).const_mul (1/2)).ae_eq (vel_odd_ae p).symm
  fiber := by
    filter_upwards [stat_fiber_pair p hl hα] with w ⟨⟨i1, f1⟩, ⟨i2, f2⟩⟩
    refine ⟨(i1.sub i2).const_mul (1/2), fun X hX => ?_⟩
    show 1/2*(statSol p ℓ α (X,w)-statSol p ℓ α (X,reflectNormal w))=
      1/2*(statSol p ℓ α (0,w)-statSol p ℓ α (0,reflectNormal w))+
        ∫ Y in Ioc 0 X, 1/2*(statDer p ℓ α (Y,w)-statDer p ℓ α (Y,reflectNormal w))
    have s : Ioc (0:ℝ) X ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hX.2
    rw [integral_const_mul, integral_sub (i1.mono_set s) (i2.mono_set s), f1 X hX, f2 X hX]; ring

/-! ### The bulk equations `h1`, `h2` -/

omit hl hα in
theorem theta_toLp {f : PacketPoint → ℝ} (hf : MemLp f 2 μ) :
    (theta_memLp hf).toLp _=normalPullR (hf.toLp f) := by
  refine Lp.ext ((theta_memLp hf).coeFn_toLp.trans ?_)
  have := normal_point_law.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  exact (this.symm.trans (normal_pullR_ae _).symm)

omit hl hα in
/-- `toLp(½(f±f∘ϑ))=½(f±ϑf)`. -/
theorem even_toLp {f : PacketPoint → ℝ} (hf : MemLp f 2 μ) (h : MemLp (evenOf f) 2 μ) :
    h.toLp _=(1/2:ℝ) • (hf.toLp f+normalPullR (hf.toLp f)) := by
  rw [← theta_toLp hf, ← MemLp.toLp_add, ← MemLp.toLp_const_smul]; rfl

omit hl hα in
theorem odd_toLp {f : PacketPoint → ℝ} (hf : MemLp f 2 μ) (h : MemLp (oddOf f) 2 μ) :
    h.toLp _=(1/2:ℝ) • (hf.toLp f-normalPullR (hf.toLp f)) := by
  rw [← theta_toLp hf, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]; rfl

theorem flux_toLp : (stat_flux_memLp p hl hα).toLp _=
    -(field_laplace_memLp p hl hα).toLp _-α • (stat_sol_memLp p hl hα).toLp _ := by
  rw [← MemLp.toLp_neg, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; rfl

theorem even_grad : (evenState p hl hα).grad ℓ=
    (1/2:ℝ) • ((stat_flux_memLp p hl hα).toLp _-normalPullR ((stat_flux_memLp p hl hα).toLp _)) := by
  have hF := stat_flux_memLp p hl hα
  have e : (evenState p hl hα).vd_mem.toLp _=(ℓ*(1/2):ℝ) • (hF.toLp _-normalPullR (hF.toLp _)) := by
    refine Lp.ext ((evenState p hl hα).vd_mem.coeFn_toLp.trans ?_)
    have a := Lp.coeFn_smul (ℓ*(1/2):ℝ) (hF.toLp _-normalPullR (hF.toLp _))
    have c := Lp.coeFn_sub (hF.toLp _) (normalPullR (hF.toLp _))
    have d := (theta_toLp hF) ▸ (theta_memLp hF).coeFn_toLp
    filter_upwards [vel_even_ae p (ℓ:=ℓ) (α:=α), a, c, d, hF.coeFn_toLp] with x e1 e2 e3 e4 e5
    rw [e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, smul_eq_mul]
    exact e1.trans (by ring)
  unfold PrimitiveState.grad
  rw [show (evenState p hl hα).toPrimitiveState.vd_mem=(evenState p hl hα).vd_mem from rfl, e,
    smul_smul]
  congr 1; field_simp

theorem odd_grad : (oddState p hl hα).grad ℓ=
    (1/2:ℝ) • ((stat_flux_memLp p hl hα).toLp _+normalPullR ((stat_flux_memLp p hl hα).toLp _)) := by
  have hF := stat_flux_memLp p hl hα
  have e : (oddState p hl hα).vd_mem.toLp _=(ℓ*(1/2):ℝ) • (hF.toLp _+normalPullR (hF.toLp _)) := by
    refine Lp.ext ((oddState p hl hα).vd_mem.coeFn_toLp.trans ?_)
    have a := Lp.coeFn_smul (ℓ*(1/2):ℝ) (hF.toLp _+normalPullR (hF.toLp _))
    have c := Lp.coeFn_add (hF.toLp _) (normalPullR (hF.toLp _))
    have d := (theta_toLp hF) ▸ (theta_memLp hF).coeFn_toLp
    filter_upwards [vel_odd_ae p (ℓ:=ℓ) (α:=α), a, c, d, hF.coeFn_toLp] with x e1 e2 e3 e4 e5
    rw [e2, Pi.smul_apply, e3, Pi.add_apply, e4, e5, smul_eq_mul]
    exact e1.trans (by ring)
  unfold PrimitiveState.grad
  rw [e, smul_smul]
  congr 1; field_simp

theorem even_vec : (evenState p hl hα).vec=
    (1/2:ℝ) • ((stat_sol_memLp p hl hα).toLp _+normalPullR ((stat_sol_memLp p hl hα).toLp _)) :=
  even_toLp _ _

theorem odd_vec : (oddState p hl hα).vec=
    (1/2:ℝ) • ((stat_sol_memLp p hl hα).toLp _-normalPullR ((stat_sol_memLp p hl hα).toLp _)) :=
  odd_toLp _ _

/-- **`h2`:** `ℓ^{-1}v∂_XO=-(𝔄+α)E`. -/
theorem stat_h2 : (oddState p hl hα).grad ℓ=-(shiftedCollision p α (evenState p hl hα).vec) := by
  rw [odd_grad p hl hα, even_vec p hl hα, flux_toLp p hl hα, field_collision p hl hα]
  simp only [shiftedCollision, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, map_add, map_sub, map_neg, real_collision_pull]
  module

/-- **`h1`:** `O=-B_αG_E`. -/
theorem stat_h1 : (oddState p hl hα).vec=-(realResolvent p ((norm_nonneg _).trans_lt hα)
    ((evenState p hl hα).grad ℓ)) := by
  have e : (evenState p hl hα).grad ℓ=-(shiftedCollision p α (oddState p hl hα).vec) := by
    rw [even_grad p hl hα, odd_vec p hl hα, flux_toLp p hl hα, field_collision p hl hα]
    simp only [shiftedCollision, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, map_add, map_sub, map_neg, real_collision_pull]
    module
  rw [e, map_neg, resolvent_shifted, neg_neg]

/-! ### The wall conditions `h3`, `h4` -/

omit hl hα in
theorem wall_alg {R a b s : ℝ} (hR : 0 ≤ R) (ha : a=R*b+s*((1-R)/2)) :
    1/2*(a-b)=-((1-R)/(1+R)*(1/2*(a+b)-s/2)) := by
  have : (1+R)≠0 := by linarith
  rw [ha]; field_simp; ring

omit hl hα in
include p in
theorem velocity_sign_pos {k : SlabWave} (h : 0<Real.sin (normalAngle k.1)) : 0<normalVelocity ν k :=
  div_pos h (band_frequency_pos (limit_mass_positive p _ _) _)

omit hl hα in
include p in
theorem velocity_sign_neg {k : SlabWave} (h : Real.sin (normalAngle k.1)<0) : normalVelocity ν k<0 :=
  div_neg_of_neg_of_pos h (band_frequency_pos (limit_mass_positive p _ _) _)

/-- **`h3`:** `vO_L=-w(E_L-t_L)`. -/
theorem stat_h3 : ∀ᵐ k ∂waveLaw, normalVelocity ν k*(oddState p hl hα).left k=
    -(slabWeight ν k*((evenState p hl hα).left k-1/2)) := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  filter_upwards [stat_admissible_ae p hl hα] with k ⟨h1, h2⟩
  have va := normal_velocity_abs p k
  have R0 := (exit_reflection_mem p k).1
  simp only [PrimitiveState.left, oddState, evenState, oddOf, evenOf, thetaPt, slabWeight, ← va]
  rcases lt_or_gt_of_ne h1.1 with hs|hs
  · have i := stat_incoming p hl hα0 h2
    have s' : 0<Real.sin (normalAngle (reflectNormal k).1) := by rw [(reflect_angle_trig k).1]; linarith
    rw [wall_pos_sin s', reflect_twice, reflection_reflect] at i
    simp only [wallPos, impactSignR, Bool.false_eq_true, if_false] at i
    rw [abs_of_neg (velocity_sign_neg p hs)]
    have := wall_alg R0 i
    linear_combination (-normalVelocity ν k)*this
  · have i := stat_incoming p hl hα0 h1
    rw [wall_pos_sin hs] at i
    simp only [wallPos, impactSignR, Bool.false_eq_true, if_false] at i
    rw [abs_of_pos (velocity_sign_pos p hs)]
    have := wall_alg R0 i
    linear_combination (normalVelocity ν k)*this

theorem trace_right_even : ∀ᵐ k ∂waveLaw, (evenState p hl hα).right k=evenOf (statSol p ℓ α) (1,k) := by
  filter_upwards [(evenState p hl hα).fiber] with k ⟨_, f⟩
  exact (f 1 ⟨zero_le_one, le_rfl⟩).symm

theorem trace_right_odd : ∀ᵐ k ∂waveLaw, (oddState p hl hα).right k=oddOf (statSol p ℓ α) (1,k) := by
  filter_upwards [(oddState p hl hα).fiber] with k ⟨_, f⟩
  exact (f 1 ⟨zero_le_one, le_rfl⟩).symm

/-- **`h4`:** `vO_R=w(E_R-t_R)`, `t_R=-1/2`. -/
theorem stat_h4 : ∀ᵐ k ∂waveLaw, normalVelocity ν k*(oddState p hl hα).right k=
    slabWeight ν k*((evenState p hl hα).right k+1/2) := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  filter_upwards [stat_admissible_ae p hl hα, trace_right_even p hl hα, trace_right_odd p hl hα]
    with k ⟨h1, h2⟩ tE tO
  rw [tE, tO]
  have va := normal_velocity_abs p k
  have R0 := (exit_reflection_mem p k).1
  simp only [oddOf, evenOf, thetaPt, slabWeight, ← va]
  rcases lt_or_gt_of_ne h1.1 with hs|hs
  · have i := stat_incoming p hl hα0 h1
    rw [wall_neg_sin hs] at i
    simp only [wallPos, impactSignR, if_true] at i
    rw [abs_of_neg (velocity_sign_neg p hs)]
    have := wall_alg R0 i
    linear_combination (normalVelocity ν k)*this
  · have i := stat_incoming p hl hα0 h2
    have s' : Real.sin (normalAngle (reflectNormal k).1)<0 := by rw [(reflect_angle_trig k).1]; linarith
    rw [wall_neg_sin s', reflect_twice, reflection_reflect] at i
    simp only [wallPos, impactSignR, if_true] at i
    rw [abs_of_pos (velocity_sign_pos p hs)]
    have := wall_alg R0 i
    linear_combination (-normalVelocity ν k)*this

/-- **R27 (257)–(258) for the stationary state:** `min\mathcal D_α=∑_bt_b∫w(t_b-E_b)`. -/
theorem stat_primal_value :
    primalWidth p ℓ ((norm_nonneg _).trans_lt hα)=∫ k, (slabWeight ν k*(1/2)*(1/2-(evenState p hl hα).left k)+
        slabWeight ν k*(-1/2)*(-1/2-(evenState p hl hα).right k)) ∂waveLaw :=
  (primal_minimum p ((norm_nonneg _).trans_lt hα) (evenState p hl hα) (oddState p hl hα)
    (stat_h1 p hl hα) (stat_h2 p hl hα) (stat_h3 p hl hα) (stat_h4 p hl hα) hl).2

end
end SlabHeat3D
