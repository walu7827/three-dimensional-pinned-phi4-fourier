import SlabHeat3D.M7Thick

/-! # M7, R27 §3: the homogeneous zero-width form controls the state

(253) controls `(I-Π)E` in every cell. On the finite-dimensional null space
`𝒩=span{1,Ω⁻¹}` multiplication by `v` is injective (`v≠0` off the grazing set),
hence bounded below. So `‖g‖²≤C(‖vg‖²+Re⟨g,Ag⟩)` in `L²(dk)`, and in every cell
of `L²(dX dk)`. Finally the left trace and `v∂_xE` control `vE`:
`∫(vE)²≤2C_w∫wE_L²+2∫(vD)²`.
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

/-! ### Multiplication by `v` on `L²(dk;ℂ)` -/

include p in
theorem vel_mul_bound (g : SlabWave → ℂ) (k : SlabWave) :
    ‖(normalVelocity ν k:ℂ)*g k‖ ≤ 1/ν*‖g k‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, normal_velocity_abs p]
  exact mul_le_mul_of_nonneg_right (exit_speed_le p k) (norm_nonneg _)

include p in
theorem vel_mul_memLp (g : K) : MemLp (fun k => (normalVelocity ν k:ℂ)*g k) 2 waveLaw :=
  (Lp.memLp g).of_le_mul
    (((Complex.measurable_ofReal.comp (normal_velocity_measurable ν)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun k => vel_mul_bound p _ k)

/-- `g ↦ vg`. -/
def velMul (g : K) : K := (vel_mul_memLp p g).toLp _

theorem vel_mul_ae (g : K) : ⇑(velMul p g) =ᵐ[waveLaw] fun k => (normalVelocity ν k:ℂ)*g k :=
  (vel_mul_memLp p g).coeFn_toLp

theorem vel_mul_norm_le (g : K) : ‖velMul p g‖ ≤ 1/ν*‖g‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [vel_mul_ae p g] with k a
    rw [a]; exact vel_mul_bound p _ k)

/-- Multiplication by `v` as a bounded operator on `L²(dk;ℂ)`. -/
def velMulL : K →L[ℂ] K := LinearMap.mkContinuous
  { toFun := velMul p
    map_add' := fun f g => by
      refine Lp.ext ?_
      filter_upwards [vel_mul_ae p (f+g), vel_mul_ae p f, vel_mul_ae p g, Lp.coeFn_add f g,
        Lp.coeFn_add (velMul p f) (velMul p g)] with k a b c d e
      rw [a, e, Pi.add_apply, b, c, d, Pi.add_apply, mul_add]
    map_smul' := fun c f => by
      refine Lp.ext ?_
      filter_upwards [vel_mul_ae p (c • f), vel_mul_ae p f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c (velMul p f)] with k a b d e
      rw [a, RingHom.id_apply, e, Pi.smul_apply, b, d, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring }
  (1/ν) (vel_mul_norm_le p)

theorem vel_mulL_apply (g : K) : velMulL p g=velMul p g := rfl

include p in
theorem velocity_ne_zero_ae : ∀ᵐ k ∂waveLaw, normalVelocity ν k ≠ 0 := by
  filter_upwards [exit_wave_regular] with k h
  unfold normalVelocity
  exact div_ne_zero h (band_frequency_pos (limit_mass_positive p _ _) _).ne'

theorem vel_mul_injective {g : K} (h : velMulL p g=0) : g=0 := by
  have h' := vel_mul_ae p g
  rw [← vel_mulL_apply, h] at h'
  refine Lp.ext ?_
  filter_upwards [h', Lp.coeFn_zero ℂ 2 waveLaw, velocity_ne_zero_ae p]
    with k a b c
  rw [b, Pi.zero_apply]
  rw [b, Pi.zero_apply] at a
  have : (normalVelocity ν k:ℂ)*g k=0 := a.symm
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast c)

/-- On the finite-dimensional null space, `‖n‖≤c‖vn‖`. -/
theorem null_vel_bound : ∃ c, 0 ≤ c ∧ ∀ n ∈ collisionNull ν p, ‖n‖ ≤ c*‖velMulL p n‖ := by
  set N := collisionNull ν p
  haveI : FiniteDimensional ℂ N := collisionNull_finite p
  let f : N →ₗ[ℂ] K := (velMulL p : K →ₗ[ℂ] K).comp N.subtype
  have inj : Function.Injective f := by
    intro a b hab
    have : velMulL p ((a:K)-b)=0 := by
      rw [map_sub]; exact sub_eq_zero.2 hab
    exact Subtype.ext (sub_eq_zero.1 (vel_mul_injective p this))
  obtain ⟨Kc, -, hK⟩ := (f.injective_iff_antilipschitz).1 inj
  refine ⟨Kc, Kc.2, fun n hn => ?_⟩
  have := hK.le_mul_dist ⟨n,hn⟩ 0
  rw [map_zero, dist_zero_right, dist_zero_right] at this
  exact this

/-- **The cellwise coercivity:** `‖g‖²≤C(‖vg‖²+Re⟨g,Ag⟩)` in `L²(dk;ℂ)`. -/
theorem slice_coercive : ∃ C, 0<C ∧ ∀ g : K,
    ‖g‖^2 ≤ C*(‖velMulL p g‖^2+RCLike.re ⟪g,bareCollisionOperator ν p g⟫_ℂ) := by
  obtain ⟨δ,δ0,hδ⟩ := collision_gap p
  obtain ⟨c,c0,hc⟩ := null_vel_bound p
  set N := collisionNull ν p
  haveI : FiniteDimensional ℂ N := collisionNull_finite p
  set A := bareCollisionOperator ν p
  have sy : ∀ f g : K, ⟪A f,g⟫_ℂ=⟪f,A g⟫_ℂ := fun f g => (bare_collision_isPositive p).1 f g
  set D := c*(1/ν)+1
  set M := max (2*c^2) (2*D^2/δ)
  have hD : 0<D := by positivity
  have M0 : 0<M := lt_max_of_lt_right (by positivity)
  refine ⟨M, M0, fun g => ?_⟩
  have hn0 : N.starProjection g ∈ N := Submodule.starProjection_apply_mem _ _
  have hh0 : g-N.starProjection g ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal g
  generalize N.starProjection g = n at hn0 hh0
  obtain ⟨h, hdef⟩ : ∃ h, h=g-n := ⟨_, rfl⟩
  rw [← hdef] at hh0
  have hn := hn0
  have hh := hh0
  have An : A n=0 := by
    have : n ∈ LinearMap.ker (A : K →ₗ[ℂ] K) := by rw [collision_null_eq p]; exact hn
    exact this
  have gs : g=n+h := by rw [hdef]; abel
  have form : RCLike.re ⟪g,A g⟫_ℂ=RCLike.re ⟪A h,h⟫_ℂ := by
    have e1 : ⟪n,A h⟫_ℂ=0 := by rw [← sy, An, inner_zero_left]
    have e2 : A g=A h := by rw [gs, map_add, An, zero_add]
    rw [e2, gs, inner_add_left, e1, zero_add, sy]
  have gap := hδ h hh
  have nb := hc n hn
  have vn : ‖velMulL p n‖ ≤ ‖velMulL p g‖+1/ν*‖h‖ := by
    have : velMulL p n=velMulL p g-velMulL p h := by
      rw [← map_sub, hdef, sub_sub_cancel]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (vel_mul_norm_le p h))
  have gn : ‖g‖ ≤ ‖n‖+‖h‖ := by
    calc ‖g‖=‖n+h‖ := by rw [← gs]
      _ ≤ _ := norm_add_le _ _
  set X := ‖velMulL p g‖
  set Y := ‖h‖
  have g1 : ‖g‖ ≤ c*X+D*Y := by
    calc ‖g‖ ≤ ‖n‖+Y := gn
      _ ≤ c*(X+1/ν*Y)+Y := add_le_add (nb.trans (mul_le_mul_of_nonneg_left vn c0)) le_rfl
      _ = _ := by ring
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  calc ‖g‖^2 ≤ (c*X+D*Y)^2 := pow_le_pow_left₀ (norm_nonneg _) g1 2
    _ ≤ 2*c^2*X^2+2*D^2*Y^2 := by nlinarith [sq_nonneg (c*X-D*Y)]
    _ ≤ M*X^2+M*(δ*Y^2) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg X)) ?_
        have : 2*D^2*Y^2=(2*D^2/δ)*(δ*Y^2) := by field_simp
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ M*(X^2+RCLike.re ⟪g,A g⟫_ℂ) := by
        rw [form]; nlinarith [mul_le_mul_of_nonneg_left gap M0.le]

/-! ### The joint estimate on `L²(dX dk;ℝ)` -/

/-- `∫(vf)²dXdk`. -/
def velEnergy (ν : ℝ) (f : HR) : ℝ := ∫ x, (normalVelocity ν x.2*f x)^2 ∂μ

include p in
theorem vel_energy_integrable (f : HR) :
    Integrable (fun x : PacketPoint => (normalVelocity ν x.2*f x)^2) μ := by
  have hf : Integrable (fun x => f x^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine (hf.const_mul ((1/ν)^2)).mono'
    ((((normal_velocity_measurable ν).comp measurable_snd).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have h1 : normalVelocity ν x.2^2 ≤ (1/ν)^2 := by
    rw [← sq_abs, normal_velocity_abs p]
    exact pow_le_pow_left₀ (exit_speed_nonneg ν _) (exit_speed_le p _) 2
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem K_norm_sq (u : K) : ‖u‖^2=∫ k, ‖u k‖^2 ∂waveLaw := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜:=ℂ) _ _)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ _).symm

theorem slice_vel_energy (f : HR) : ∀ᵐ X ∂cellLaw,
    ‖velMulL p (waveSlices (realEmbed f) X)‖^2=∫ k, (normalVelocity ν k*f (X,k))^2 ∂waveLaw := by
  have h1 := Measure.ae_ae_of_ae_prod (real_embed_ae f)
  filter_upwards [wave_slices_ae (realEmbed f), h1] with X a b
  rw [K_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [vel_mul_ae p (waveSlices (realEmbed f) X), a, b] with k c d e
  rw [vel_mulL_apply, c, d, e, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **R27 §3:** `‖f‖²≤C(∫(vf)²+⟨f,𝔄f⟩)` on `L²(dX dk;ℝ)`. -/
theorem joint_coercive : ∃ C, 0<C ∧ ∀ f : HR,
    ‖f‖^2 ≤ C*(velEnergy ν f+⟪f,realCollision p f⟫_ℝ) := by
  obtain ⟨C,C0,hC⟩ := slice_coercive p
  refine ⟨C, C0, fun f => ?_⟩
  set g := realEmbed f
  obtain ⟨hi, he⟩ := joint_slice_form p g
  have hv := vel_energy_integrable p f
  have ve : velEnergy ν f=∫ X, ‖velMulL p (waveSlices g X)‖^2 ∂cellLaw := by
    unfold velEnergy
    rw [integral_prod _ hv]
    exact (integral_congr_ae (slice_vel_energy p f)).symm
  have vi : Integrable (fun X => ‖velMulL p (waveSlices g X)‖^2) cellLaw :=
    hv.integral_prod_left.congr (by
      filter_upwards [slice_vel_energy p f] with X a; exact a.symm)
  rw [← real_embed_norm_eq, real_collision_re, he, ve, slice_norm_sq, ← integral_add vi hi,
    ← integral_const_mul]
  refine integral_mono_ae (slice_sq_integrable g) ((vi.add hi).const_mul C) ?_
  exact Eventually.of_forall fun X => hC _

/-! ### The left trace and `vD` control `vE` -/

theorem real_lp_norm_sq {α : Type*} [MeasurableSpace α] {m : Measure α} (u : Lp ℝ 2 m) :
    ‖u‖^2=∫ x, (u x)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- `(∫_0^XF)²≤∫_0^1F²` for `0≤X≤1`. -/
theorem abs_integral_sq_le {F : ℝ → ℝ} (hF : IntegrableOn F (Ioc 0 1))
    (hF2 : Integrable (fun X => F X^2) cellLaw) {X : ℝ} (hX : X ∈ Icc (0:ℝ) 1) :
    (∫ Y in Ioc 0 X, F Y)^2 ≤ ∫ Y, F Y^2 ∂cellLaw := by
  have hc : Integrable F cellLaw := by
    unfold cellLaw
    exact (integrableOn_Ico_iff_integrableOn_Ioo).2 ((integrableOn_Ioc_iff_integrableOn_Ioo).1 hF)
  set m := ∫ Y, |F Y| ∂cellLaw
  have h1 : |∫ Y in Ioc 0 X, F Y| ≤ m := by
    calc |∫ Y in Ioc 0 X, F Y| ≤ ∫ Y in Ioc 0 X, |F Y| := abs_integral_le_integral_abs
      _ ≤ ∫ Y in Ioc 0 1, |F Y| :=
          setIntegral_mono_set hF.abs (Eventually.of_forall fun _ => abs_nonneg _)
            (Ioc_subset_Ioc_right hX.2).eventuallyLE
      _ = m := cell_integral_eq _
  have h2 : m^2 ≤ ∫ Y, F Y^2 ∂cellLaw := by
    have i1 : Integrable (fun Y => |F Y|) cellLaw := hc.abs
    have v : 0 ≤ ∫ Y, (|F Y|-m)^2 ∂cellLaw := integral_nonneg fun _ => sq_nonneg _
    have e : (∫ Y, (|F Y|-m)^2 ∂cellLaw)=(∫ Y, F Y^2 ∂cellLaw)-2*m*m+m^2 := by
      have : (fun Y => (|F Y|-m)^2)=fun Y => (F Y^2-2*m*|F Y|)+m^2 := by
        funext Y; rw [sub_sq, sq_abs]; ring
      have i2 : Integrable (fun Y => F Y^2-2*m*|F Y|) cellLaw := hF2.sub (i1.const_mul _)
      rw [this, integral_add i2 (integrable_const _),
        integral_sub hF2 (i1.const_mul _), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]; rfl
    nlinarith
  calc (∫ Y in Ioc 0 X, F Y)^2=|∫ Y in Ioc 0 X, F Y|^2 := (sq_abs _).symm
    _ ≤ m^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- **The trace estimate:** `∫(vE)²≤2C_w∫wE_L²+2∫(vD)²`. -/
theorem vel_energy_trace (P : PrimitiveState ν) :
    velEnergy ν P.vec ≤ 2*faceConst ν*‖P.leftVec p‖^2+2*‖P.vgrad‖^2 := by
  have ev : velEnergy ν P.vec=∫ x, (normalVelocity ν x.2*P.e x)^2 ∂μ := by
    unfold velEnergy; refine integral_congr_ae ?_
    filter_upwards [P.e_mem.coeFn_toLp] with x a
    have a' : P.vec x=P.e x := a
    rw [a']
  have gv : ‖P.vgrad‖^2=∫ x, (normalVelocity ν x.2*P.d x)^2 ∂μ := by
    rw [real_lp_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [P.vd_mem.coeFn_toLp] with x a
    have a' : P.vgrad x=normalVelocity ν x.2*P.d x := a
    rw [a']
  have lv : ‖P.leftVec p‖^2=∫ k, slabWeight ν k*P.left k^2 ∂waveLaw := by
    rw [real_lp_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [(weighted_trace_mem p (P.left_traceL2 p)).coeFn_toLp] with k a
    have a' : P.leftVec p k=Real.sqrt (slabWeight ν k)*P.left k := a
    rw [a', mul_pow, Real.sq_sqrt (slab_weight_nonneg p k)]
  have Ie : Integrable (fun x : PacketPoint => (normalVelocity ν x.2*P.e x)^2) μ := by
    refine (vel_energy_integrable p P.vec).congr ?_
    filter_upwards [P.e_mem.coeFn_toLp] with x a
    have a' : P.vec x=P.e x := a
    rw [a']
  have Id : Integrable (fun x : PacketPoint => (normalVelocity ν x.2*P.d x)^2) μ :=
    (memLp_two_iff_integrable_sq P.vd_mem.aestronglyMeasurable).1 P.vd_mem
  have It : Integrable (fun k => slabWeight ν k*P.left k^2) waveLaw := by
    have := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (P.leftVec p))).1
      (Lp.memLp (P.leftVec p))
    refine this.congr ?_
    filter_upwards [(weighted_trace_mem p (P.left_traceL2 p)).coeFn_toLp] with k a
    have a' : P.leftVec p k=Real.sqrt (slabWeight ν k)*P.left k := a
    rw [a', mul_pow, Real.sq_sqrt (slab_weight_nonneg p k)]
  have cell_ae : ∀ᵐ X ∂cellLaw, X ∈ Ico (0:ℝ) 1 := by
    unfold cellLaw; exact ae_restrict_mem measurableSet_Ico
  have fiber : ∀ᵐ k ∂waveLaw, (∫ X, (normalVelocity ν k*P.e (X,k))^2 ∂cellLaw) ≤
      2*faceConst ν*(slabWeight ν k*P.left k^2)+
        2*∫ X, (normalVelocity ν k*P.d (X,k))^2 ∂cellLaw := by
    filter_upwards [P.fiber, Ie.prod_left_ae, Id.prod_left_ae] with k ⟨hF, hrep⟩ ie id
    set v := normalVelocity ν k
    have pt : ∀ᵐ X ∂cellLaw, (v*P.e (X,k))^2 ≤
        2*(v*P.left k)^2+2*∫ Y, (v*P.d (Y,k))^2 ∂cellLaw := by
      filter_upwards [cell_ae] with X hX
      rw [hrep X (Ico_subset_Icc_self hX), mul_add, ← integral_const_mul]
      have b := abs_integral_sq_le (F:=fun Y => v*P.d (Y,k)) (hF.const_mul v) id
        (Ico_subset_Icc_self hX)
      have : P.left k=P.e0 k := rfl
      rw [this]
      nlinarith [sq_nonneg (v*P.e0 k-∫ Y in Ioc 0 X, v*P.d (Y,k))]
    have wv := velocity_sq_le_weight p k
    calc (∫ X, (v*P.e (X,k))^2 ∂cellLaw) ≤
          ∫ X, (2*(v*P.left k)^2+2*∫ Y, (v*P.d (Y,k))^2 ∂cellLaw) ∂cellLaw :=
          integral_mono_ae ie (integrable_const _) pt
      _ = 2*(v*P.left k)^2+2*∫ Y, (v*P.d (Y,k))^2 ∂cellLaw := by simp
      _ ≤ _ := by
          unfold faceConst
          nlinarith [mul_le_mul_of_nonneg_right wv (sq_nonneg (P.left k))]
  rw [ev, gv, lv, integral_prod_symm _ Ie, integral_prod_symm _ Id]
  calc (∫ k, ∫ X, (normalVelocity ν (X,k).2*P.e (X,k))^2 ∂cellLaw ∂waveLaw) ≤
        ∫ k, (2*faceConst ν*(slabWeight ν k*P.left k^2)+
          2*∫ X, (normalVelocity ν k*P.d (X,k))^2 ∂cellLaw) ∂waveLaw :=
        integral_mono_ae Ie.integral_prod_right
          ((It.const_mul _).add (Id.integral_prod_right.const_mul 2)) fiber
    _ = _ := by
        rw [integral_add (It.const_mul _) (Id.integral_prod_right.const_mul 2), integral_const_mul,
          integral_const_mul]

/-- **R27 §3, coercivity on states:** `‖E‖²≤C(⟨E,𝔄E⟩+∫wE_L²+∫(vD)²)`. -/
theorem state_coercive : ∃ C, 0<C ∧ ∀ P : PrimitiveState ν,
    ‖P.vec‖^2 ≤ C*(⟪P.vec,realCollision p P.vec⟫_ℝ+‖P.leftVec p‖^2+‖P.vgrad‖^2) := by
  obtain ⟨C,C0,hC⟩ := joint_coercive p
  have hw := face_const_pos p
  refine ⟨C*(2*faceConst ν+2+1), by positivity, fun P => ?_⟩
  have a := hC P.vec
  have b := vel_energy_trace p P
  have c := real_collision_nonneg p P.vec
  set A := ⟪P.vec,realCollision p P.vec⟫_ℝ
  set L := ‖P.leftVec p‖^2
  set G := ‖P.vgrad‖^2
  have hL : 0 ≤ L := sq_nonneg _
  have hG : 0 ≤ G := sq_nonneg _
  have hA : 0 ≤ A := c
  calc ‖P.vec‖^2 ≤ C*(velEnergy ν P.vec+A) := a
    _ ≤ C*((2*faceConst ν+2+1)*(A+L+G)) := by
        apply mul_le_mul_of_nonneg_left _ C0.le
        nlinarith [mul_nonneg hw.le hA, mul_nonneg hw.le hG]
    _ = _ := by ring

end
end SlabHeat3D
