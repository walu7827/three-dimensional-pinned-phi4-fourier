import SlabHeat3D.M7OddResolvent
import SlabHeat3D.M6StatGraph

/-! # M7, R27 (254): the odd inverse moment `K=⟨v,A_-^{-1}v⟩`

States constant in position are lifted by `ι g(X,k)=g(k)`. The joint
collision operator acts on them as the single-cell operator,
`A(ιh)=ι(Ah)` (`joint_lift`), and kills states whose every slice is constant
(`joint_slice_const`). The real cell operator `a g=Re A g` inherits
symmetry, reflection symmetry and the coercivity of `a+P_+` from `L²(dXdk)`.
Hence `ψ=A_-^{-1}v` exists in `L²(dk)`: it is odd, `aψ=v`, it is the only
odd solution, and `ιψ=C_0^{-1}ιv`. Finally `K=⟨v,ψ⟩∈(0,∞)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option synthInstance.maxHeartbeats 400000

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "LW" => Lp ℝ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

theorem snd_law : MeasurePreserving (Prod.snd : PacketPoint → SlabWave) μ waveLaw :=
  measurePreserving_snd

/-- `ιh(X,k)=h(k)` on complex states. -/
def liftC : K →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ Prod.snd snd_law

/-- `ιg(X,k)=g(k)` on real states. -/
def liftR : LW →ₗᵢ[ℝ] HR := Lp.compMeasurePreservingₗᵢ ℝ Prod.snd snd_law

theorem liftC_ae (h : K) : ⇑(liftC h) =ᵐ[μ] fun x => h x.2 :=
  Lp.coeFn_compMeasurePreserving _ snd_law

theorem liftR_ae (g : LW) : ⇑(liftR g) =ᵐ[μ] fun x => g x.2 :=
  Lp.coeFn_compMeasurePreserving _ snd_law

theorem liftR_injective : Function.Injective (liftR : LW → HR) := (liftR : LW →ₗᵢ[ℝ] HR).injective

/-- **`A(ιh)=ι(Ah)`.** -/
theorem joint_lift (h : K) : jointCollision p (liftC h)=liftC (bareCollisionOperator ν p h) := by
  have t := joint_collision_iff p (Lp.memLp (liftC h)) (liftC (bareCollisionOperator ν p h))
  rw [Lp.toLp_coeFn] at t
  refine (t.mp ?_).symm
  filter_upwards [Measure.ae_ae_of_ae_prod (liftC_ae h),
    Measure.ae_ae_of_ae_prod (liftC_ae (bareCollisionOperator ν p h))] with X a b
  have u : MemLp (fun k => liftC h (X,k)) 2 waveLaw := (Lp.memLp h).ae_eq (a.mono fun k e => e.symm)
  refine ⟨u, ?_⟩
  have : u.toLp _=h := Lp.ext (u.coeFn_toLp.trans a)
  rw [this]; exact b

/-- States whose slices are constants are annulled. -/
theorem joint_slice_const {f : PacketPoint → ℂ} (m : MemLp f 2 μ)
    (hf : ∀ᵐ X ∂cellLaw, ∃ c : ℂ, ∀ᵐ k ∂waveLaw, f (X,k)=c) : jointCollision p (m.toLp f)=0 := by
  have t := joint_collision_iff p m 0
  refine (t.mp ?_).symm
  filter_upwards [hf, Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℂ 2 μ)] with X ⟨c, hc⟩ z
  have one := memLp_wave (f:=fun _ : SlabWave => (1:ℂ)) continuous_const
  have u : MemLp (fun k => f (X,k)) 2 waveLaw :=
    (one.const_mul c).ae_eq (hc.mono fun k e => by simp [e])
  refine ⟨u, ?_⟩
  have e : u.toLp _=c • one.toLp _ := by
    apply Lp.ext
    filter_upwards [u.coeFn_toLp, Lp.coeFn_smul c (one.toLp _), one.coeFn_toLp, hc] with k a b d g
    rw [a, b, Pi.smul_apply, d, g]; simp
  rw [e, map_smul, collision_null_one p one, smul_zero]
  filter_upwards [z, Lp.coeFn_zero ℂ 2 waveLaw] with k a b
  rw [a, b]; rfl

/-! ### The real cell operator -/

/-- Real functions of `k` inside the complex ones. -/
def embedW : LW →L[ℝ] K := Complex.ofRealCLM.compLpL 2 waveLaw

/-- The real part on `L²(dk)`. -/
def realPartW : K →L[ℝ] LW := Complex.reCLM.compLpL 2 waveLaw

theorem embedW_ae (g : LW) : ⇑(embedW g) =ᵐ[waveLaw] fun k => (g k : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM g

theorem realPartW_ae (z : K) : ⇑(realPartW z) =ᵐ[waveLaw] fun k => (z k).re :=
  ContinuousLinearMap.coeFn_compLpL Complex.reCLM z

theorem embedW_norm (g : LW) : ‖embedW g‖≤‖g‖ := by
  have := (Complex.ofRealCLM.compLpL 2 waveLaw).le_opNorm g
  refine this.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.norm_compLpL_le _).trans ((by rw [Complex.ofRealCLM_norm]))

theorem realPartW_norm (z : K) : ‖realPartW z‖≤‖z‖ := by
  have := (Complex.reCLM.compLpL 2 waveLaw).le_opNorm z
  refine this.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.norm_compLpL_le _).trans ((by rw [Complex.reCLM_norm]))

theorem real_smul_complexW (c : ℝ) (g : K) : c • g=(c:ℂ) • g := by
  exact (Complex.coe_smul c g).symm

/-- **The real cell operator** `a g=Re A g`. -/
def cellCollision : LW →L[ℝ] LW :=
  LinearMap.mkContinuous
    { toFun := fun g => realPartW (bareCollisionOperator ν p (embedW g))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply]
        rw [real_smul_complexW, map_smul, ← real_smul_complexW, map_smul] }
    ‖bareCollisionOperator ν p‖ (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖realPartW (bareCollisionOperator ν p (embedW g))‖≤‖bareCollisionOperator ν p (embedW g)‖ :=
            realPartW_norm _
        _ ≤ ‖bareCollisionOperator ν p‖*‖embedW g‖ := (bareCollisionOperator ν p).le_opNorm _
        _ ≤ ‖bareCollisionOperator ν p‖*‖g‖ :=
            mul_le_mul_of_nonneg_left (embedW_norm g) (norm_nonneg _))

theorem cell_collision_apply (g : LW) :
    cellCollision p g=realPartW (bareCollisionOperator ν p (embedW g)) := rfl

theorem real_embed_lift (g : LW) : realEmbed (liftR g)=liftC (embedW g) := by
  apply Lp.ext
  have n := snd_law.quasiMeasurePreserving
  filter_upwards [real_embed_ae (liftR g), liftR_ae g, liftC_ae (embedW g), n.ae (embedW_ae g)]
    with x a b c d
  rw [a, b, c, d]

theorem real_part_lift (z : K) : realPart (liftC z)=liftR (realPartW z) := by
  apply Lp.ext
  have n := snd_law.quasiMeasurePreserving
  filter_upwards [real_part_ae (liftC z), liftR_ae (realPartW z), liftC_ae z, n.ae (realPartW_ae z)]
    with x a b c d
  rw [a, b, c, d]

/-- **`𝔄(ιg)=ι(ag)`.** -/
theorem real_collision_lift (g : LW) : realCollision p (liftR g)=liftR (cellCollision p g) := by
  rw [real_collision_apply, real_embed_lift, joint_lift, real_part_lift, cell_collision_apply]

theorem lift_inner (g h : LW) : ⟪liftR g,liftR h⟫_ℝ=⟪g,h⟫_ℝ := LinearIsometry.inner_map_map _ _ _

theorem cell_collision_symm (g h : LW) : ⟪cellCollision p g,h⟫_ℝ=⟪g,cellCollision p h⟫_ℝ := by
  rw [← lift_inner, ← lift_inner, ← real_collision_lift, ← real_collision_lift, real_collision_symm]

/-- The normal reflection on `L²(dk)`. -/
def pullW : LW →ₗᵢ[ℝ] LW := Lp.compMeasurePreservingₗᵢ ℝ reflectNormal m7_reflect_law

theorem pullW_ae (g : LW) : ⇑(pullW g) =ᵐ[waveLaw] fun k => g (reflectNormal k) :=
  Lp.coeFn_compMeasurePreserving _ m7_reflect_law

theorem lift_pull (g : LW) : liftR (pullW g)=normalPullR (liftR g) := by
  apply Lp.ext
  have n := snd_law.quasiMeasurePreserving
  have q := normal_point_law.quasiMeasurePreserving
  filter_upwards [liftR_ae (pullW g), n.ae (pullW_ae g), normal_pullR_ae (liftR g),
    q.ae (liftR_ae g)] with x a b c d
  rw [a, b, c, d]

/-- The even projection on `L²(dk)`. -/
def evenW : LW →L[ℝ] LW := (1/2:ℝ) • (ContinuousLinearMap.id ℝ LW+pullW.toContinuousLinearMap)

theorem lift_even (g : LW) : liftR (evenW g)=evenProj (liftR g) := by
  change liftR ((1/2:ℝ) • (g+pullW g))=(1/2:ℝ) • (liftR g+normalPullR (liftR g))
  rw [map_smul, map_add, lift_pull]

/-- `c_0=a+P_+` on `L²(dk)`. -/
def cellShift : LW →L[ℝ] LW := cellCollision p+evenW

theorem lift_cell_shift (g : LW) : liftR (cellShift p g)=zeroShift p 0 (liftR g) := by
  change liftR (cellCollision p g+evenW g)=_
  rw [map_add, ← real_collision_lift, lift_even, zero_shift_apply, zero_smul, add_zero]

theorem cell_shift_isUnit : IsUnit (cellShift p) := by
  obtain ⟨m,m0,hm⟩ := zero_shift_lower p
  set T := cellShift p
  have co : IsCoercive ((innerSL ℝ : LW →L[ℝ] LW →L[ℝ] ℝ).comp T) := by
    refine ⟨m, m0, fun u => ?_⟩
    have := hm 0 le_rfl (liftR u)
    rw [← lift_cell_shift, lift_inner, LinearIsometry.norm_map] at this
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm]; nlinarith [norm_nonneg u]
  set e := co.continuousLinearEquivOfBilin
  have he : (e : LW →L[ℝ] LW)=T := by
    ext1 v
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearEquiv.coe_coe, IsCoercive.continuousLinearEquivOfBilin_apply]; rfl
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, he⟩

/-! ### `v` and `ψ=A_-^{-1}v` -/

include p in
theorem velocity_memLp : MemLp (normalVelocity ν) 2 waveLaw :=
  MemLp.of_bound (normal_velocity_measurable ν).aestronglyMeasurable (1/ν)
    (Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, normal_velocity_abs p]; exact exit_speed_le p k)

/-- `v∈L²(dk)`. -/
def velW : LW := (velocity_memLp p).toLp _

theorem velW_ae : ⇑(velW p) =ᵐ[waveLaw] normalVelocity ν := (velocity_memLp p).coeFn_toLp

theorem velW_odd : pullW (velW p)=-velW p := by
  apply Lp.ext
  filter_upwards [pullW_ae (velW p), m7_reflect_law.quasiMeasurePreserving.ae (velW_ae p),
    velW_ae p, Lp.coeFn_neg (velW p)] with k a b c d
  rw [a, b, d, Pi.neg_apply, c, velocity_reflect]

theorem lift_vel_odd : normalPullR (liftR (velW p))=-liftR (velW p) := by
  rw [← lift_pull, velW_odd, map_neg]

/-- **`ψ=A_-^{-1}v`**, defined as `c_0^{-1}v`. -/
def oddMoment : LW := Ring.inverse (cellShift p) (velW p)

theorem cell_shift_moment : cellShift p (oddMoment p)=velW p := by
  have := Ring.mul_inverse_cancel _ (cell_shift_isUnit p)
  rw [oddMoment, ← ContinuousLinearMap.mul_apply, this, ContinuousLinearMap.one_apply]

/-- `ιψ=C_0^{-1}ιv`. -/
theorem lift_moment : liftR (oddMoment p)=oddResolvent p 0 (liftR (velW p)) := by
  rw [← cell_shift_moment p, lift_cell_shift, odd_resolvent_shift p le_rfl]

/-- **`ψ` is odd and `A_-ψ=v`.** -/
theorem odd_moment_eq : pullW (oddMoment p)=-oddMoment p ∧ cellCollision p (oddMoment p)=velW p := by
  obtain ⟨h1, h2⟩ := odd_resolvent_inverts p (lift_vel_odd p)
  rw [← lift_moment] at h1 h2
  refine ⟨liftR_injective ?_, liftR_injective ?_⟩
  · rw [lift_pull, h1, map_neg]
  · rw [← real_collision_lift, h2]

/-- **Uniqueness of the odd solution of `A_-ψ=v`.** -/
theorem odd_moment_unique {φ : LW} (hφ : pullW φ=-φ) (h : cellCollision p φ=velW p) :
    φ=oddMoment p := by
  have e : cellShift p φ=velW p := by
    change cellCollision p φ+evenW φ=_
    have : evenW φ=0 := by
      change (1/2:ℝ) • (φ+pullW φ)=0; rw [hφ, add_neg_cancel, smul_zero]
    rw [this, add_zero, h]
  have := Ring.inverse_mul_cancel _ (cell_shift_isUnit p)
  calc φ=Ring.inverse (cellShift p) (cellShift p φ) := by
        rw [← ContinuousLinearMap.mul_apply, this, ContinuousLinearMap.one_apply]
    _ = oddMoment p := by rw [e]; rfl

/-- **R27 (254):** `K=K_{3,11}=⟨v,A_-^{-1}v⟩`. -/
def oddConductivity : ℝ := ⟪velW p,oddMoment p⟫_ℝ

theorem odd_conductivity_lift :
    oddConductivity p=⟪liftR (velW p),oddResolvent p 0 (liftR (velW p))⟫_ℝ := by
  rw [← lift_moment, lift_inner]; rfl

include p in
theorem velW_ne_zero : velW p ≠ 0 := by
  intro h
  have z : ∀ᵐ k ∂waveLaw, normalVelocity ν k=0 := by
    filter_upwards [velW_ae p, Lp.coeFn_zero ℝ 2 waveLaw, h ▸ (velW_ae p)] with k a b c
    rw [← a]; rw [h]; exact b
  have r : ∀ᵐ k ∂waveLaw, normalVelocity ν k≠0 := by
    filter_upwards [exit_wave_regular] with k hk
    unfold normalVelocity
    exact div_ne_zero hk (band_frequency_pos (limit_mass_positive p _ _) _).ne'
  have := (z.and r).exists
  obtain ⟨k, a, b⟩ := this
  exact b a

/-- **R27 (254): `K∈(0,∞)`.** -/
theorem odd_conductivity_pos : 0<oddConductivity p := by
  rw [odd_conductivity_lift]
  have c := odd_resolvent_coercive p le_rfl (liftR (velW p))
  rw [LinearIsometry.norm_map] at c
  have n : 0<‖velW p‖^2 := by
    have := norm_pos_iff.2 (velW_ne_zero p); positivity
  have : 0<‖realCollision p‖+0+1 := by positivity
  nlinarith

end
end SlabHeat3D
