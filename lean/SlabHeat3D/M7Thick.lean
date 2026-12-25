import SlabHeat3D.M7Face

/-! # M7, R27 (261)–(262): the thick slab

Upper bound: the linear profile `E=1/2-x/ℓ` lies in the collision kernel,
has no face cost, and its derivative term is `K/ℓ`. Lower bound: for every
`E∈𝒳`, `K²≤(ℓK+2B_*)𝒟_0(E)` by the three dual estimates of `M7Face`.
Hence `K²/(ℓK+2B_*)≤G_ℓ(0)≤K/ℓ`, `0≤1/G_ℓ(0)-ℓ/K≤2B_*/K²`, `G_ℓ(0)>0`, and
`ℓG_ℓ(0)→K=⟨v,A_-^{-1}v⟩` as `ℓ→∞`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "LW" => Lp ℝ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

theorem cell_mem_ae : ∀ᵐ x ∂μ, x.1 ∈ Ico (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst :
    Measure.QuasiMeasurePreserving Prod.fst (cellLaw.prod waveLaw) cellLaw).ae
    (by unfold cellLaw; exact ae_restrict_mem measurableSet_Ico)

theorem linear_memLp : MemLp (fun x : PacketPoint => 1/2-x.1) 2 μ :=
  MemLp.of_bound ((measurable_const.sub measurable_fst).aestronglyMeasurable) (1/2)
    (by filter_upwards [cell_mem_ae] with x hx
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])

include p in
theorem linear_vd_memLp : MemLp (fun x : PacketPoint => normalVelocity ν x.2*(-1)) 2 μ :=
  ((velocity_memLp p).comp_measurePreserving snd_law).neg.congr_norm
    ((((normal_velocity_measurable ν).comp measurable_snd).mul measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

theorem ioc_const (X : ℝ) (hX : 0 ≤ X) : (∫ Y in Ioc (0:ℝ) X, (-1:ℝ))=-X := by
  rw [setIntegral_const, smul_eq_mul, mul_neg_one, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), sub_zero]

/-- **The linear profile** `E=1/2-x/ℓ`, i.e. `E(X)=1/2-X`. -/
def linearState : GraphState ν where
  e := fun x => 1/2-x.1
  d := fun _ => -1
  e0 := fun _ => 1/2
  e_mem := linear_memLp
  d_meas := measurable_const
  e0_meas := measurable_const
  vd_mem := linear_vd_memLp p
  fiber := Eventually.of_forall fun k => ⟨integrableOn_const (by simp), fun X hX => by
    change 1/2-X=1/2+∫ Y in Ioc (0:ℝ) X, (-1:ℝ)
    rw [ioc_const X hX.1]; ring⟩
  even := Eventually.of_forall fun _ => rfl

theorem linear_left : (linearState p).left=fun _ => 1/2 := rfl

theorem linear_right (k : SlabWave) : (linearState p).right k=-1/2 := by
  change 1/2+∫ Y in Ioc (0:ℝ) 1, (-1:ℝ)=-1/2
  rw [ioc_const 1 zero_le_one]; ring

/-- The linear profile is in the collision kernel: `𝔄E=0`. -/
theorem linear_collision : realCollision p (linearState p).vec=0 := by
  have m : MemLp (fun x : PacketPoint => ((1/2-x.1 : ℝ) : ℂ)) 2 μ :=
    linear_memLp.ofReal
  have e : realEmbed (linearState p).vec=m.toLp _ := by
    apply Lp.ext
    filter_upwards [real_embed_ae (linearState p).vec, (linearState p).e_mem.coeFn_toLp,
      m.coeFn_toLp] with x a b c
    rw [a, c]
    change (((linearState p).e_mem.toLp _ x : ℝ) : ℂ)=_
    rw [b]; rfl
  rw [real_collision_apply, e, joint_slice_const p m (Eventually.of_forall fun X =>
    ⟨((1/2-X : ℝ) : ℂ), Eventually.of_forall fun k => rfl⟩), map_zero]

theorem linear_vgrad : (linearState p).vgrad=-liftR (velW p) := by
  apply Lp.ext
  have n := snd_law.quasiMeasurePreserving
  filter_upwards [(linearState p).vd_mem.coeFn_toLp, Lp.coeFn_neg (liftR (velW p)),
    liftR_ae (velW p), n.ae (velW_ae p)] with x a b c d
  change (linearState p).vd_mem.toLp _ x=_
  rw [a, b, Pi.neg_apply, c, d]
  change normalVelocity ν x.2*(-1)=_; ring

/-- **The upper bound (261):** `𝒟_0(1/2-x/ℓ)=K/ℓ`. -/
theorem linear_zero_form {ℓ : ℝ} (hl : 0<ℓ) : zeroForm p ℓ (linearState p)=oddConductivity p/ℓ := by
  unfold zeroForm
  have g : (linearState p).grad ℓ=(-ℓ⁻¹) • liftR (velW p) := by
    change ℓ⁻¹ • (linearState p).vgrad=_
    rw [linear_vgrad, smul_neg, neg_smul]
  rw [linear_collision, inner_zero_right, g, map_smul, inner_smul_left, inner_smul_right,
    ← odd_conductivity_lift]
  simp only [linear_left, linear_right, conj_trivial]
  norm_num
  field_simp

theorem zero_width_upper {ℓ : ℝ} (hl : 0<ℓ) : zeroWidth p ℓ ≤ oddConductivity p/ℓ :=
  (zero_width_le p hl _).trans_eq (linear_zero_form p hl)

/-- `2T₁T₂≤c₁d₂+c₂d₁` from `T_i²≤c_id_i`. -/
theorem pair_cs {T1 T2 c1 c2 d1 d2 : ℝ} (h1 : T1^2 ≤ c1*d1) (h2 : T2^2 ≤ c2*d2)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) : 2*T1*T2 ≤ c1*d2+c2*d1 := by
  have hb : 0 ≤ c1*d2+c2*d1 := by positivity
  have sq : (2*T1*T2)^2 ≤ (c1*d2+c2*d1)^2 := by
    have a : T1^2*T2^2 ≤ (c1*d1)*(c2*d2) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (c1*d2-c2*d1)]
  exact (abs_le_of_sq_le_sq' sq hb).2

/-- Three-term Cauchy–Schwarz. -/
theorem three_cs {T1 T2 T3 c1 c2 c3 d1 d2 d3 : ℝ} (h1 : T1^2 ≤ c1*d1) (h2 : T2^2 ≤ c2*d2)
    (h3 : T3^2 ≤ c3*d3) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) : (T1+T2+T3)^2 ≤ (c1+c2+c3)*(d1+d2+d3) := by
  have a := pair_cs h1 h2 hc1 hc2 hd1 hd2
  have b := pair_cs h1 h3 hc1 hc3 hd1 hd3
  have c := pair_cs h2 h3 hc2 hc3 hd2 hd3
  nlinarith

theorem odd_conductivity_integral :
    oddConductivity p=∫ k, normalVelocity ν k*oddMoment p k ∂waveLaw := by
  unfold oddConductivity
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [velW_ae p] with k a
  rw [a]
  first
  | (simp only [RCLike.inner_apply, conj_trivial]; ring)
  | (rw [real_inner_eq_re_inner]; simp; ring)
  | (simp only [inner]; ring)
  | rfl

/-- **The lower bound (261):** `K²≤(ℓK+2B_*)𝒟_0(E)` for every state. -/
theorem zero_form_lower {ℓ : ℝ} (hl : 0<ℓ) (E : GraphState ν) :
    oddConductivity p^2 ≤ (ℓ*oddConductivity p+2*faceMoment p)*zeroForm p ℓ E := by
  set K := oddConductivity p
  set B := faceMoment p
  set ψ := oddMoment p
  obtain ⟨iL, hL⟩ := face_dual p (E.left_traceL2 p) (1/2)
  obtain ⟨iR, hR⟩ := face_dual p (E.right_traceL2 p) (-1/2)
  have eR : (∫ k, slabWeight ν k*(E.right k- -1/2)^2 ∂waveLaw)=
      ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw := by
    congr 1; funext k; ring
  rw [eR] at hR
  set TL := ∫ k, normalVelocity ν k*ψ k*(1/2-E.left k) ∂waveLaw
  set TR := ∫ k, normalVelocity ν k*ψ k*(-1/2-E.right k) ∂waveLaw
  have iv : Integrable (fun k => normalVelocity ν k*ψ k) waveLaw :=
    (velocity_memLp p).integrable_mul (Lp.memLp ψ)
  -- the interior term
  set G := E.grad ℓ
  have hvg : E.vgrad=ℓ • G := by
    change E.vgrad=ℓ • (ℓ⁻¹ • E.vgrad); rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have mid : (∫ k, normalVelocity ν k*ψ k*(E.right k-E.left k) ∂waveLaw)=
      ℓ*⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ := by
    rw [← lift_vgrad, hvg, inner_smul_right, lift_moment]
  have split : (∫ k, normalVelocity ν k*ψ k*(E.right k-E.left k) ∂waveLaw)=TL-TR-K := by
    have e2 := integral_sub (iL.sub iR) iv
    simp only [Pi.sub_apply] at e2
    rw [show K=∫ k, normalVelocity ν k*ψ k ∂waveLaw from odd_conductivity_integral p,
      ← integral_sub iL iR, ← e2]
    congr 1; funext k; ring
  have hK : K=TL+(-TR)+(-(ℓ*⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ)) := by
    rw [← mid, split]; ring
  have hM : (-(ℓ*⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ))^2 ≤
      (ℓ*K)*(ℓ*⟪G,oddResolvent p 0 G⟫_ℝ) := by
    have cs := odd_resolvent_cs p (liftR (velW p)) G
    rw [← odd_conductivity_lift] at cs
    have : (-(ℓ*⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ))^2=
        ℓ^2*(⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ)^2 := by ring
    rw [this]
    calc ℓ^2*(⟪oddResolvent p 0 (liftR (velW p)),G⟫_ℝ)^2 ≤ ℓ^2*(K*⟪G,oddResolvent p 0 G⟫_ℝ) :=
          mul_le_mul_of_nonneg_left cs (sq_nonneg ℓ)
      _ = _ := by ring
  have hTR : (-TR)^2 ≤ B*∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw := by
    rw [neg_sq]; exact hR
  have hB := face_moment_nonneg p
  have hK0 := (odd_conductivity_pos p).le
  have hDL : 0 ≤ ∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have hDR : 0 ≤ ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have hDD : 0 ≤ ℓ*⟪G,oddResolvent p 0 G⟫_ℝ :=
    mul_nonneg hl.le (odd_resolvent_nonneg p le_rfl G)
  have t := three_cs hL hTR hM hB hB (by positivity) hDL hDR hDD
  rw [← hK] at t
  have hA : 0 ≤ ℓ*⟪E.vec,realCollision p E.vec⟫_ℝ := mul_nonneg hl.le (real_collision_nonneg p _)
  have form : zeroForm p ℓ E=ℓ*⟪E.vec,realCollision p E.vec⟫_ℝ+
      ((∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
        (∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw)+ℓ*⟪G,oddResolvent p 0 G⟫_ℝ) := by
    unfold zeroForm; ring
  rw [form]
  have : 0 ≤ ℓ*K+2*B := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hA this]

/-- **R27 (261):** `K²/(ℓK+2B_*)≤G_ℓ(0)≤K/ℓ`. -/
theorem m7_r27_261 {ℓ : ℝ} (hl : 0<ℓ) :
    oddConductivity p^2/(ℓ*oddConductivity p+2*faceMoment p) ≤ zeroWidth p ℓ ∧
      zeroWidth p ℓ ≤ oddConductivity p/ℓ := by
  refine ⟨?_, zero_width_upper p hl⟩
  have hK := odd_conductivity_pos p
  have hB := face_moment_nonneg p
  have hD : 0<ℓ*oddConductivity p+2*faceMoment p := by positivity
  haveI : Nonempty (GraphState ν) := ⟨GraphState.zero⟩
  refine le_ciInf fun E => ?_
  rw [div_le_iff₀ hD, mul_comm]
  exact zero_form_lower p hl E

/-- **`G_ℓ(0)>0`.** -/
theorem zero_width_pos {ℓ : ℝ} (hl : 0<ℓ) : 0<zeroWidth p ℓ := by
  have hK := odd_conductivity_pos p
  have hB := face_moment_nonneg p
  exact lt_of_lt_of_le (by positivity) (m7_r27_261 p hl).1

/-- **R27 (261), resistance form:** `0≤1/G_ℓ(0)-ℓ/K≤2B_*/K²`. -/
theorem m7_r27_261_resistance {ℓ : ℝ} (hl : 0<ℓ) :
    0 ≤ 1/zeroWidth p ℓ-ℓ/oddConductivity p ∧
      1/zeroWidth p ℓ-ℓ/oddConductivity p ≤ 2*faceMoment p/oddConductivity p^2 := by
  obtain ⟨lo, up⟩ := m7_r27_261 p hl
  have hK := odd_conductivity_pos p
  have hB := face_moment_nonneg p
  have hG := zero_width_pos p hl
  constructor
  · rw [sub_nonneg, div_le_div_iff₀ hK hG]
    rw [le_div_iff₀ hl] at up; linarith
  · have hD : 0<ℓ*oddConductivity p+2*faceMoment p := by positivity
    have : 1/zeroWidth p ℓ ≤ (ℓ*oddConductivity p+2*faceMoment p)/oddConductivity p^2 := by
      rw [div_le_div_iff₀ hG (by positivity), one_mul]
      rw [div_le_iff₀ hD] at lo; linarith
    have e : (ℓ*oddConductivity p+2*faceMoment p)/oddConductivity p^2=
        ℓ/oddConductivity p+2*faceMoment p/oddConductivity p^2 := by
      field_simp
    linarith

/-- **R27 (262):** `ℓG_ℓ(0)→K=⟨v,A_-^{-1}v⟩` as `ℓ→∞`. -/
theorem m7_r27_262 : Tendsto (fun ℓ => ℓ*zeroWidth p ℓ) atTop (𝓝 (oddConductivity p)) := by
  set K := oddConductivity p
  set B := faceMoment p
  have hK := odd_conductivity_pos p
  have hB := face_moment_nonneg p
  have den : Tendsto (fun ℓ : ℝ => ℓ*K+2*B) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hK)
  have low : Tendsto (fun ℓ : ℝ => K-2*B*K/(ℓ*K+2*B)) atTop (𝓝 K) := by
    have := (tendsto_const_nhds (x:=2*B*K)).div_atTop den
    simpa using (tendsto_const_nhds (x:=K)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ℓ hl
    have lo := (m7_r27_261 p hl).1
    have hD : 0<ℓ*K+2*B := by positivity
    have e : K-2*B*K/(ℓ*K+2*B)=ℓ*(K^2/(ℓ*K+2*B)) := by
      rw [mul_div_assoc', eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']; ring
    rw [e]; exact mul_le_mul_of_nonneg_left lo hl.le
  · filter_upwards [eventually_gt_atTop 0] with ℓ hl
    have up := (m7_r27_261 p hl).2
    calc ℓ*zeroWidth p ℓ ≤ ℓ*(K/ℓ) := mul_le_mul_of_nonneg_left up hl.le
      _ = K := by field_simp


end
end SlabHeat3D
