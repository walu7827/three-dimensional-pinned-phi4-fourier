import SlabHeat3D.M6CollisionReal
import SlabHeat3D.NullSpan

/-! # M7, R27 (253)–(254): the gap on normal-odd states of `L²(dX dk)`

Proposition pr:gap (M3, `collision_gap`) gives `δ‖f‖²≤Re⟨Af,f⟩` on the
complement of `𝒩=span{1,Ω⁻¹}` in `L²(dk)`. Both invariants are even under
the normal reflection `ϑ`, so a normal-odd function is orthogonal to `𝒩`
(R27 §2: the kernel is even). Applied in every position cell, this gives
`δ‖f‖²≤⟨f,𝔄f⟩` for every normal-odd `f∈L²(dX dk;ℝ)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace ComplexConjugate
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
local notation "D" => Lp (Lp ℂ 2 waveLaw) 2 cellLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ} (p : 0<ν)

theorem m7_reflect_law : MeasurePreserving reflectNormal waveLaw waveLaw := axis_wave_law none

theorem m7_reflect_twice (w : SlabWave) : reflectNormal (reflectNormal w)=w := by
  rcases w with ⟨a, b⟩; simp [reflectNormal]

theorem m7_reflect_embedding : MeasurableEmbedding reflectNormal :=
  (MeasurableEquiv.ofInvolutive _ m7_reflect_twice m7_reflect_law.measurable).measurableEmbedding

/-- `Ω` is even under the normal reflection. -/
theorem leg_freq_reflect (w : SlabWave) : legFreq ν (reflectNormal w)=legFreq ν w := by
  rcases w with ⟨a, b⟩
  simp only [legFreq, bareFrequency, reflectNormal]
  congr 2
  have : fourier (1:ℤ) (-a)=conj (fourier 1 a) := by
    rw [← fourier_neg, show (-(1:ℤ))=-1 from rfl]
    simp [fourier_apply]
  rw [this, Complex.conj_re]

/-- An odd function is orthogonal to an even one. -/
theorem inner_even_odd {φ h : K} (hφ : ∀ᵐ k ∂waveLaw, φ (reflectNormal k)=φ k)
    (hh : ∀ᵐ k ∂waveLaw, h (reflectNormal k)=-h k) : ⟪φ,h⟫_ℂ=0 := by
  rw [L2.inner_def]
  set F := fun k => ⟪φ k,h k⟫_ℂ
  have e := m7_reflect_law.integral_comp m7_reflect_embedding F
  have e2 : (fun k => F (reflectNormal k)) =ᵐ[waveLaw] fun k => -F k := by
    filter_upwards [hφ, hh] with k a b
    simp only [F, a, b, inner_neg_right]
  rw [integral_congr_ae e2, integral_neg] at e
  change ∫ k, F k ∂waveLaw=0
  linear_combination (-1/2:ℂ)*e

theorem null_one_even : ∀ᵐ k ∂waveLaw, (nullOne : K) (reflectNormal k)=nullOne k := by
  have e := (memLp_wave (f:=fun _ : SlabWave => (1:ℂ)) continuous_const).coeFn_toLp
  filter_upwards [e, m7_reflect_law.quasiMeasurePreserving.ae e] with k a b
  unfold nullOne; rw [a, b]

theorem null_inv_even : ∀ᵐ k ∂waveLaw, (nullInv ν p) (reflectNormal k)=nullInv ν p k := by
  have e := (memLp_wave (invFreq_cont p)).coeFn_toLp
  filter_upwards [e, m7_reflect_law.quasiMeasurePreserving.ae e] with k a b
  unfold nullInv; rw [a, b, leg_freq_reflect]

/-- **Odd functions lie in `𝒩^⊥`** (the null space is even). -/
theorem odd_mem_perp {h : K} (hh : ∀ᵐ k ∂waveLaw, h (reflectNormal k)=-h k) :
    h ∈ (collisionNull ν p)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_even_odd null_one_even hh,
    inner_even_odd (null_inv_even p) hh, mul_zero, mul_zero, add_zero]

/-- The slices of a normal-odd state are odd. -/
theorem odd_slices {g : H} (hg : normalPull g=-g) :
    ∀ᵐ X ∂cellLaw, ∀ᵐ k ∂waveLaw, waveSlices g X (reflectNormal k)=-waveSlices g X k := by
  have h1 := normal_pull_ae g
  rw [hg] at h1
  have h2 : ∀ᵐ x ∂μ, g (x.1,reflectNormal x.2)=-g x := by
    filter_upwards [h1, Lp.coeFn_neg g] with x a b
    rw [← a, b, Pi.neg_apply]
  filter_upwards [wave_slices_ae g, Measure.ae_ae_of_ae_prod h2] with X hs hc
  filter_upwards [m7_reflect_law.quasiMeasurePreserving.ae hs, hs, hc] with k a b c
  rw [a, b, c]

/-- `Re⟨g,Ag⟩=∫Re⟨g_X,Ag_X⟩dX` and its integrability. -/
theorem joint_slice_form (g : H) :
    Integrable (fun X => RCLike.re ⟪waveSlices g X,bareCollisionOperator ν p (waveSlices g X)⟫_ℂ)
      cellLaw ∧
    RCLike.re ⟪g,jointCollision p g⟫_ℂ=
      ∫ X, RCLike.re ⟪waveSlices g X,bareCollisionOperator ν p (waveSlices g X)⟫_ℂ ∂cellLaw := by
  let S := (waveSliceEquiv : H ≃ₗᵢ[ℂ] D)
  let A := bareCollisionOperator ν p
  have e1 : ⟪g,jointCollision p g⟫_ℂ=⟪S g,S (jointCollision p g)⟫_ℂ :=
    (LinearIsometryEquiv.inner_map_map S _ _).symm
  have e2 : S (jointCollision p g)=A.compLpL 2 cellLaw (S g) := by
    change S (S.symm (A.compLpL 2 cellLaw (S g)))=_
    exact S.apply_symm_apply _
  have ae := ContinuousLinearMap.coeFn_compLpL A (S g)
  have key : ∀ᵐ X ∂cellLaw, ⟪(S g) X,(A.compLpL 2 cellLaw (S g)) X⟫_ℂ=⟪(S g) X,A ((S g) X)⟫_ℂ :=
    ae.mono fun X h => by rw [h]
  have hint : Integrable (fun X => ⟪(S g) X,A ((S g) X)⟫_ℂ) cellLaw := by
    have := MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (S g) (A.compLpL 2 cellLaw (S g))
    exact this.congr (ae.mono fun X h => by simp only [h])
  refine ⟨hint.re, ?_⟩
  rw [e1, e2, MeasureTheory.L2.inner_def]
  erw [integral_congr_ae key]
  erw [← integral_re hint]
  rfl

theorem slice_norm_sq (g : H) : ‖g‖^2=∫ X, ‖waveSlices g X‖^2 ∂cellLaw := by
  rw [← wave_slices_norm g, @norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) _ _)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ _).symm

theorem slice_sq_integrable (g : H) : Integrable (fun X => ‖waveSlices g X‖^2) cellLaw :=
  (Lp.memLp (waveSlices g)).integrable_norm_pow two_ne_zero

/-- **The gap on normal-odd complex states.** -/
theorem joint_odd_gap : ∃ δ,0<δ ∧ ∀ g : H,normalPull g=-g →
    δ*‖g‖^2 ≤ RCLike.re ⟪g,jointCollision p g⟫_ℂ := by
  obtain ⟨δ,δ0,hδ⟩ := collision_gap p
  refine ⟨δ,δ0,fun g hg => ?_⟩
  obtain ⟨hi, he⟩ := joint_slice_form p g
  rw [he, slice_norm_sq, ← integral_const_mul]
  refine integral_mono_ae ((slice_sq_integrable g).const_mul δ) hi ?_
  filter_upwards [odd_slices hg] with X hX
  have := hδ _ (odd_mem_perp p hX)
  rwa [← inner_conj_symm, RCLike.conj_re] at this

theorem real_embed_norm_eq (f : HR) : ‖realEmbed f‖=‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (g:=f) ?_]
  filter_upwards [real_embed_ae f] with x a
  rw [a, Complex.norm_real]

theorem real_collision_re (f : HR) :
    ⟪f,realCollision p f⟫_ℝ=RCLike.re ⟪realEmbed f,jointCollision p (realEmbed f)⟫_ℂ := by
  rw [real_collision_apply, real_inner_realPart, ← complex_inner_realEmbed]; rfl

/-- **R27 (253)–(254): the gap on normal-odd states**, `δ‖f‖²≤⟨f,𝔄f⟩`. -/
theorem real_odd_gap : ∃ δ,0<δ ∧ ∀ f : HR,normalPullR f=-f → δ*‖f‖^2 ≤ ⟪f,realCollision p f⟫_ℝ := by
  obtain ⟨δ,δ0,hδ⟩ := joint_odd_gap p
  refine ⟨δ,δ0,fun f hf => ?_⟩
  have h := hδ (realEmbed f) (by rw [← real_embed_pull, hf, map_neg])
  rwa [real_embed_norm_eq, ← real_collision_re] at h

end
end SlabHeat3D
