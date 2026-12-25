import SlabHeat3D.M7Zero

/-! # M7, R27 (255) and the three dualities behind (261)

(255): with `s=|sin k₁|`, `a=1-cos k₁` and `Ω` the band frequency,
`w=|v|(1-R)/(1+R)=2s²/(a²+Ω²+s²)` while `v²=s²/Ω²`. Since `a²+s²≤5` and
`Ω≥ν`, `v²≤(1/2+5/(2ν²))w`: the face weight pays for grazing rays. Hence
`B_*=∫(vψ)²/w<∞` for `ψ=A_-^{-1}v`.

The lower bound (261) splits `K=∫vψ(t_L-E_L)-∫_0^ℓ⟨ψ,v∂_xE⟩+∫vψ(E_R-t_R)`
and estimates each term by its dual cost: the two faces by weighted
Cauchy–Schwarz against `∫w(E_b-t_b)²`, the interior by Cauchy–Schwarz for
the positive form `A_-^{-1}`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "LW" => Lp ℝ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

theorem weight_formula {Ω s a : ℝ} (hΩ : 0<Ω) (hs : 0 ≤ s) :
    s/Ω*(1-(a^2+(Ω-s)^2)/(a^2+(Ω+s)^2))/(1+(a^2+(Ω-s)^2)/(a^2+(Ω+s)^2))=
      2*s^2/(a^2+Ω^2+s^2) := by
  have hD : 0<a^2+(Ω+s)^2 := by positivity
  have hS : 0<a^2+Ω^2+s^2 := by positivity
  have h1 : 1+(a^2+(Ω-s)^2)/(a^2+(Ω+s)^2)=2*(a^2+Ω^2+s^2)/(a^2+(Ω+s)^2) := by
    field_simp; ring
  have h2 : 1-(a^2+(Ω-s)^2)/(a^2+(Ω+s)^2)=4*Ω*s/(a^2+(Ω+s)^2) := by
    field_simp; ring
  rw [h1, h2]
  field_simp
  ring

include p in
/-- **(255):** `v²≤(1/2+5/(2ν²))w`. -/
theorem velocity_sq_le_weight (k : SlabWave) :
    normalVelocity ν k^2 ≤ (1/2+5/(2*ν^2))*slabWeight ν k := by
  set θ := normalAngle k.1
  set Ω := bandFrequency (limitingNormalMass ν k.2.1 k.2.2) θ
  have hΩ : 0<Ω := band_frequency_pos (limit_mass_positive p _ _) θ
  have hνΩ : ν ≤ Ω := band_ge p k
  have hw : slabWeight ν k=2*|Real.sin θ|^2/((1-Real.cos θ)^2+Ω^2+|Real.sin θ|^2) := by
    rw [← weight_formula hΩ (abs_nonneg _)]; rfl
  have hv : normalVelocity ν k^2=|Real.sin θ|^2/Ω^2 := by
    unfold normalVelocity; rw [div_pow, sq_abs]
  rw [hw, hv]
  set s := |Real.sin θ|
  set a := 1-Real.cos θ
  have a2 : a^2 ≤ 4 := by nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  have s2 : s^2 ≤ 1 := by rw [sq_abs]; exact Real.sin_sq_le_one θ
  have hS : 0<a^2+Ω^2+s^2 := by positivity
  have hq : 1 ≤ Ω^2/ν^2 := (one_le_div (by positivity)).2 (by nlinarith)
  have key : a^2+Ω^2+s^2 ≤ 2*(1/2+5/(2*ν^2))*Ω^2 := by
    have : 2*(1/2+5/(2*ν^2))*Ω^2=Ω^2+5*(Ω^2/ν^2) := by field_simp
    rw [this]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc s^2=s^2*1 := by ring
    _ ≤ s^2*(2*(1/2+5/(2*ν^2))*Ω^2/(a^2+Ω^2+s^2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        rw [le_div_iff₀ hS]; linarith
    _ = _ := by ring

/-- The face constant `C_w=1/2+5/(2ν²)`. -/
def faceConst (ν : ℝ) : ℝ := 1/2+5/(2*ν^2)

include p in
theorem face_const_pos : 0<faceConst ν := by unfold faceConst; positivity

include p in
theorem velocity_zero_of_weight {k : SlabWave} (h : slabWeight ν k=0) : normalVelocity ν k=0 := by
  have := velocity_sq_le_weight p k
  rw [h, mul_zero] at this
  exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

include p in
/-- `(vφ)²/w≤C_wφ²`. -/
theorem face_ratio_le (φ : ℝ) (k : SlabWave) :
    (normalVelocity ν k*φ)^2/slabWeight ν k ≤ faceConst ν*φ^2 := by
  have hc := face_const_pos p
  rcases (slab_weight_nonneg p k).eq_or_lt with h|h
  · rw [← h, div_zero]; positivity
  · rw [div_le_iff₀ h, mul_pow]
    have := velocity_sq_le_weight p k
    have : normalVelocity ν k^2*φ^2 ≤ faceConst ν*slabWeight ν k*φ^2 :=
      mul_le_mul_of_nonneg_right this (sq_nonneg φ)
    linarith

/-- **`B_*=∫(vψ)²/w`**, the face cost of `ψ=A_-^{-1}v`. -/
def faceMoment : ℝ :=
  ∫ k, (normalVelocity ν k*oddMoment p k)^2/slabWeight ν k ∂waveLaw

theorem face_ratio_meas (g : LW) :
    AEStronglyMeasurable (fun k => (normalVelocity ν k*g k)^2/slabWeight ν k) waveLaw :=
  ((((normal_velocity_measurable ν).aemeasurable.mul (Lp.aestronglyMeasurable g).aemeasurable).pow_const
    2).div (slab_weight_measurable ν).aemeasurable).aestronglyMeasurable

include p in
/-- **`B_*<∞`:** the integrand is integrable. -/
theorem face_ratio_integrable (g : LW) :
    Integrable (fun k => (normalVelocity ν k*g k)^2/slabWeight ν k) waveLaw := by
  refine (((Lp.memLp g).integrable_sq).const_mul (faceConst ν)).mono' (face_ratio_meas g)
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (slab_weight_nonneg p k))]
  exact face_ratio_le p _ k

theorem face_moment_nonneg : 0 ≤ faceMoment p :=
  integral_nonneg fun k => div_nonneg (sq_nonneg _) (slab_weight_nonneg p k)

/-- Cauchy–Schwarz for the integral on `L²(dk)`. -/
theorem integral_cs {f g : SlabWave → ℝ} (hf : MemLp f 2 waveLaw) (hg : MemLp g 2 waveLaw) :
    (∫ k, f k*g k ∂waveLaw)^2 ≤ (∫ k, f k^2 ∂waveLaw)*(∫ k, g k^2 ∂waveLaw) := by
  have c := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_toLp_any, inner_toLp_any, inner_toLp_any] at c
  simpa [sq] using c

/-- **A face term against its cost:** `(∫vψ(c-a))²≤B_*∫w(a-c)²`. -/
theorem face_dual {a : SlabWave → ℝ} (ha : TraceL2 ν a) (c : ℝ) :
    Integrable (fun k => normalVelocity ν k*oddMoment p k*(c-a k)) waveLaw ∧
    (∫ k, normalVelocity ν k*oddMoment p k*(c-a k) ∂waveLaw)^2 ≤
      faceMoment p*∫ k, slabWeight ν k*(a k-c)^2 ∂waveLaw := by
  set ψ := oddMoment p
  let f := fun k => normalVelocity ν k*ψ k/Real.sqrt (slabWeight ν k)
  let g := fun k => Real.sqrt (slabWeight ν k)*(c-a k)
  have hg : MemLp g 2 waveLaw := weighted_trace_mem p (traceL2_sub (traceL2_const p c) ha)
  have fsq : ∀ k, f k^2=(normalVelocity ν k*ψ k)^2/slabWeight ν k := fun k => by
    simp only [f]; rw [div_pow, Real.sq_sqrt (slab_weight_nonneg p k)]
  have gsq : ∀ k, g k^2=slabWeight ν k*(a k-c)^2 := fun k => by
    simp only [g]; rw [mul_pow, Real.sq_sqrt (slab_weight_nonneg p k)]; ring
  have hfm : AEStronglyMeasurable f waveLaw :=
    (((normal_velocity_measurable ν).aemeasurable.mul (Lp.aestronglyMeasurable ψ).aemeasurable).div
      (slab_weight_measurable ν).sqrt.aemeasurable).aestronglyMeasurable
  have hf : MemLp f 2 waveLaw := (memLp_two_iff_integrable_sq hfm).2
    ((face_ratio_integrable p ψ).congr (Eventually.of_forall fun k => (fsq k).symm))
  have fg : ∀ k, f k*g k=normalVelocity ν k*ψ k*(c-a k) := fun k => by
    simp only [f, g]
    rcases (slab_weight_nonneg p k).eq_or_lt with h|h
    · rw [← h, velocity_zero_of_weight p h.symm]; simp
    · have : 0<Real.sqrt (slabWeight ν k) := Real.sqrt_pos.2 h
      field_simp
  refine ⟨(hf.integrable_mul hg).congr (Eventually.of_forall fg), ?_⟩
  have cs := integral_cs hf hg
  simp only [fg, fsq, gsq] at cs
  exact cs

/-- Cauchy–Schwarz for `C_0^{-1}`: `⟨C_0^{-1}x,y⟩²≤⟨x,C_0^{-1}x⟩⟨y,C_0^{-1}y⟩`. -/
theorem odd_resolvent_cs (x y : HR) :
    (⟪oddResolvent p 0 x,y⟫_ℝ)^2 ≤ ⟪x,oddResolvent p 0 x⟫_ℝ * ⟪y,oddResolvent p 0 y⟫_ℝ := by
  set R := oddResolvent p 0
  have sym : ⟪x,R y⟫_ℝ=⟪R x,y⟫_ℝ := (odd_resolvent_symm p le_rfl x y).symm
  have sym2 : ⟪y,R x⟫_ℝ=⟪R x,y⟫_ℝ := by rw [real_inner_comm]
  have q : ∀ t : ℝ, 0 ≤ ⟪y,R y⟫_ℝ * (t*t)+(2*⟪R x,y⟫_ℝ)*t+⟪x,R x⟫_ℝ := by
    intro t
    have h := odd_resolvent_nonneg p le_rfl (x+t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial] at h
    rw [sym, sym2] at h; nlinarith
  have d := discrim_le_zero q
  unfold discrim at d
  nlinarith

/-- **The interior fiber identity:** `⟨ιφ,vD⟩=∫φv(E_R-E_L)dk`. -/
theorem lift_vgrad (φ : LW) (E : GraphState ν) :
    ⟪liftR φ,E.vgrad⟫_ℝ=∫ k, normalVelocity ν k*φ k*(E.right k-E.left k) ∂waveLaw := by
  have mφ : MemLp (fun x : PacketPoint => φ x.2) 2 μ := (Lp.memLp φ).comp_measurePreserving snd_law
  have hint : Integrable (fun x : PacketPoint => φ x.2*(normalVelocity ν x.2*E.d x)) μ :=
    mφ.integrable_mul E.vd_mem
  rw [L2.inner_def]
  have e1 : (fun x => ⟪liftR φ x,E.vgrad x⟫_ℝ) =ᵐ[μ]
      fun x : PacketPoint => φ x.2*(normalVelocity ν x.2*E.d x) := by
    filter_upwards [liftR_ae φ, E.vd_mem.coeFn_toLp] with x a b
    change ⟪liftR φ x,E.vd_mem.toLp _ x⟫_ℝ=_
    rw [a, b]
    first
    | rfl
    | simp only [RCLike.inner_apply, conj_trivial]
    | exact mul_comm _ _
  rw [integral_congr_ae e1, integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [E.fiber] with k ⟨hk, _⟩
  rw [integral_const_mul, integral_const_mul, ← cell_integral_eq]
  show φ k*(normalVelocity ν k*∫ X in Ioc 0 1, E.d (X,k))=
    normalVelocity ν k*φ k*((E.e0 k+∫ Y in Ioc 0 1, E.d (Y,k))-E.e0 k)
  ring

end
end SlabHeat3D
