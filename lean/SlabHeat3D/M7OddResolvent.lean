import SlabHeat3D.M7Gap

/-! # M7, R27 (256): `B_α=(A_-+α)^{-1}` down to `α=0`

`P_+=(1+ϑ)/2` is the even projection. It commutes with `𝔄`, so
`C_α=𝔄+α+P_+` satisfies `⟨f,C_αf⟩=⟨f_+,(𝔄+α+1)f_+⟩+⟨f_-,(𝔄+α)f_-⟩`,
which by the odd gap is `≥min(δ,1)‖f‖²` for every `α≥0`. On odd vectors
`C_α^{-1}` is `(A_-+α)^{-1}`: it equals the M6 resolvent `B_α` for `α>0`,
and for `α=0` it inverts `𝔄` (`odd_resolvent_inverts`). Moreover
`C_0^{-1}-C_α^{-1}=αC_α^{-1}C_0^{-1}`, so the family is norm continuous at `0`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace ComplexConjugate
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ} (p : 0<ν)

theorem normal_pullR_twice (f : HR) : normalPullR (normalPullR f)=f := by
  apply Lp.ext
  have n := normal_point_law.quasiMeasurePreserving
  filter_upwards [normal_pullR_ae (normalPullR f), n.ae (normal_pullR_ae f)] with x a b
  rw [a, b]
  simp [m7_reflect_twice]

/-- An even and an odd state are orthogonal. -/
theorem inner_even_odd_R {u w : HR} (hu : normalPullR u=u) (hw : normalPullR w=-w) :
    ⟪u,w⟫_ℝ=0 := by
  have e : ⟪normalPullR u,normalPullR w⟫_ℝ=⟪u,w⟫_ℝ := LinearIsometry.inner_map_map _ _ _
  rw [hu, hw, inner_neg_right] at e
  linarith

/-- The even projection `P_+=(1+ϑ)/2`. -/
def evenProj : HR →L[ℝ] HR :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ HR+normalPullR.toContinuousLinearMap)

theorem even_proj_apply (f : HR) : evenProj f=(1/2:ℝ) • (f+normalPullR f) := rfl

theorem even_proj_even (f : HR) : normalPullR (evenProj f)=evenProj f := by
  rw [even_proj_apply, map_smul, map_add, normal_pullR_twice, add_comm]

theorem odd_part_odd (f : HR) : normalPullR (f-evenProj f)=-(f-evenProj f) := by
  rw [map_sub, even_proj_even, even_proj_apply]
  have : f-(1/2:ℝ) • (f+normalPullR f)=(1/2:ℝ) • (f-normalPullR f) := by
    rw [smul_add, smul_sub]; module
  rw [this]
  have : normalPullR f-(1/2:ℝ) • (f+normalPullR f)=-((1/2:ℝ) • (f-normalPullR f)) := by
    rw [smul_add, smul_sub]; module
  exact this

theorem even_proj_odd {b : HR} (hb : normalPullR b=-b) : evenProj b=0 := by
  rw [even_proj_apply, hb, add_neg_cancel, smul_zero]

theorem even_proj_inner (f : HR) : ⟪f,evenProj f⟫_ℝ=‖evenProj f‖^2 := by
  have o := inner_even_odd_R (even_proj_even f) (odd_part_odd f)
  calc ⟪f,evenProj f⟫_ℝ=⟪evenProj f+(f-evenProj f),evenProj f⟫_ℝ := by rw [add_sub_cancel]
    _ = _ := by
      rw [inner_add_left, real_inner_comm (evenProj f) (f-_), o, add_zero,
        real_inner_self_eq_norm_sq]

theorem even_proj_of_even {g : HR} (hg : normalPullR g=g) : evenProj g=g := by
  rw [even_proj_apply, hg]; module

theorem collision_even_proj (f : HR) : realCollision p (evenProj f)=evenProj (realCollision p f) := by
  rw [even_proj_apply, even_proj_apply, map_smul, map_add, real_collision_pull]

/-- `C_α=𝔄+α+P_+`. -/
def zeroShift (α : ℝ) : HR →L[ℝ] HR := shiftedCollision p α+evenProj

theorem zero_shift_apply (α : ℝ) (f : HR) :
    zeroShift p α f=realCollision p f+α • f+evenProj f := rfl

theorem zero_shift_symm (α : ℝ) (u w : HR) : ⟪zeroShift p α u,w⟫_ℝ=⟪u,zeroShift p α w⟫_ℝ := by
  have hP : ⟪evenProj u,w⟫_ℝ=⟪u,evenProj w⟫_ℝ := by
    rw [even_proj_apply, even_proj_apply, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right]
    have : ⟪normalPullR u,w⟫_ℝ=⟪u,normalPullR w⟫_ℝ := by
      conv_lhs => rw [← normal_pullR_twice w]
      exact LinearIsometry.inner_map_map _ _ _
    rw [this]; simp
  simp only [zeroShift, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
    shifted_symm, hP]

/-- **Uniform coercivity of `C_α` for `α≥0`.** -/
theorem zero_shift_lower : ∃ m,0<m ∧ ∀ α,0≤α → ∀ f : HR, m*‖f‖^2 ≤ ⟪f,zeroShift p α f⟫_ℝ := by
  obtain ⟨δ,δ0,hδ⟩ := real_odd_gap p
  refine ⟨min δ 1,lt_min δ0 one_pos,fun α hα f => ?_⟩
  set u := evenProj f
  set w := f-evenProj f
  have hu := even_proj_even f
  have hw := odd_part_odd f
  have fw : f=u+w := by simp [u, w]
  have o : ⟪u,w⟫_ℝ=0 := inner_even_odd_R hu hw
  have Au : normalPullR (realCollision p u)=realCollision p u := by rw [← real_collision_pull, hu]
  have Aw : normalPullR (realCollision p w)=-realCollision p w := by
    rw [← real_collision_pull, hw, map_neg]
  have c1 : ⟪u,realCollision p w⟫_ℝ=0 := inner_even_odd_R hu Aw
  have c2 : ⟪w,realCollision p u⟫_ℝ=0 := by rw [real_inner_comm]; exact inner_even_odd_R Au hw
  have nf : ‖f‖^2=‖u‖^2+‖w‖^2 := by
    rw [fw, @norm_add_sq_real, o]; ring
  have form : ⟪f,zeroShift p α f⟫_ℝ=⟪u,realCollision p u⟫_ℝ+⟪w,realCollision p w⟫_ℝ+
      α*‖f‖^2+‖u‖^2 := by
    rw [zero_shift_apply, inner_add_right, inner_add_right, inner_smul_right, even_proj_inner,
      real_inner_self_eq_norm_sq]
    conv_lhs => rw [fw]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, c1, c2, ← fw]; ring
  have g := hδ w hw
  have a1 := real_collision_nonneg p u
  have m1 := min_le_left δ 1
  have m2 := min_le_right δ 1
  rw [form, nf]
  nlinarith [mul_le_mul_of_nonneg_right m1 (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_right m2 (sq_nonneg ‖u‖), sq_nonneg ‖f‖, mul_nonneg hα (sq_nonneg ‖f‖)]

theorem zero_shift_isUnit {α : ℝ} (hα : 0≤α) : IsUnit (zeroShift p α) := by
  obtain ⟨m,m0,hm⟩ := zero_shift_lower p
  set T := zeroShift p α
  have co : IsCoercive ((innerSL ℝ : HR →L[ℝ] HR →L[ℝ] ℝ).comp T) := by
    refine ⟨m, m0, fun u => ?_⟩
    have := hm α hα u
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm]; nlinarith [norm_nonneg u]
  set e := co.continuousLinearEquivOfBilin
  have he : (e : HR →L[ℝ] HR)=T := by
    ext1 v
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearEquiv.coe_coe, IsCoercive.continuousLinearEquivOfBilin_apply]; rfl
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, he⟩

/-- **`B_α=C_α^{-1}`** for `α≥0`; on odd vectors it is `(A_-+α)^{-1}`. -/
def oddResolvent (α : ℝ) : HR →L[ℝ] HR := Ring.inverse (zeroShift p α)

theorem shift_odd_resolvent {α : ℝ} (hα : 0≤α) (u : HR) : zeroShift p α (oddResolvent p α u)=u := by
  have := Ring.mul_inverse_cancel _ (zero_shift_isUnit p hα)
  rw [oddResolvent, ← ContinuousLinearMap.mul_apply, this, ContinuousLinearMap.one_apply]

theorem odd_resolvent_shift {α : ℝ} (hα : 0≤α) (u : HR) : oddResolvent p α (zeroShift p α u)=u := by
  have := Ring.inverse_mul_cancel _ (zero_shift_isUnit p hα)
  rw [oddResolvent, ← ContinuousLinearMap.mul_apply, this, ContinuousLinearMap.one_apply]

theorem odd_resolvent_symm {α : ℝ} (hα : 0≤α) (u w : HR) :
    ⟪oddResolvent p α u,w⟫_ℝ=⟪u,oddResolvent p α w⟫_ℝ := by
  conv_lhs => rw [← shift_odd_resolvent p hα w]
  rw [← zero_shift_symm, shift_odd_resolvent p hα]

theorem odd_resolvent_nonneg {α : ℝ} (hα : 0≤α) (u : HR) : 0 ≤ ⟪u,oddResolvent p α u⟫_ℝ := by
  obtain ⟨m,m0,hm⟩ := zero_shift_lower p
  have := hm α hα (oddResolvent p α u)
  rw [shift_odd_resolvent p hα, real_inner_comm] at this
  exact le_trans (by positivity) this

/-- `‖C_α^{-1}u‖≤‖u‖/m`. -/
theorem odd_resolvent_norm : ∃ m,0<m ∧ ∀ α,0≤α → ∀ u : HR, ‖oddResolvent p α u‖ ≤ ‖u‖/m := by
  obtain ⟨m,m0,hm⟩ := zero_shift_lower p
  refine ⟨m,m0,fun α hα u => ?_⟩
  set y := oddResolvent p α u
  have h1 := hm α hα y
  rw [shift_odd_resolvent p hα] at h1
  have h2 : ⟪y,u⟫_ℝ≤‖y‖*‖u‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ m0]
  rcases (norm_nonneg y).eq_or_lt with h0|h0
  · rw [← h0]; simp
  · nlinarith

/-- `⟨u,C_α^{-1}u⟩≥‖u‖²/(‖𝔄‖+α+1)`. -/
theorem odd_resolvent_coercive {α : ℝ} (hα : 0≤α) (u : HR) :
    ‖u‖^2 ≤ (‖realCollision p‖+α+1)*⟪u,oddResolvent p α u⟫_ℝ := by
  set y := oddResolvent p α u
  have hy : zeroShift p α y=u := shift_odd_resolvent p hα u
  have hn : ‖zeroShift p α‖ ≤ ‖realCollision p‖+α+1 := by
    unfold zeroShift shiftedCollision
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      exact mul_le_of_le_one_right hα ContinuousLinearMap.norm_id_le
    · unfold evenProj
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
      have h1 := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=HR)
      have h2 : ‖(normalPullR : HR →ₗᵢ[ℝ] HR).toContinuousLinearMap‖ ≤ 1 :=
        LinearIsometry.norm_toContinuousLinearMap_le _
      norm_num; linarith
  -- `‖u‖²=‖Cy‖²≤‖C‖⟨y,Cy⟩` for the nonnegative symmetric `C`
  have pos : ∀ z : HR, 0 ≤ ⟪z,zeroShift p α z⟫_ℝ := fun z => by
    obtain ⟨m,m0,hm⟩ := zero_shift_lower p
    exact le_trans (by positivity) (hm α hα z)
  have q : ∀ t : ℝ, 0≤⟪u,zeroShift p α u⟫_ℝ*(t*t)+(2*⟪u,u⟫_ℝ)*t+⟪y,zeroShift p α y⟫_ℝ := by
    intro t
    have h := pos (y+t • u)
    have sy : ⟪u,zeroShift p α y⟫_ℝ=⟪u,u⟫_ℝ := by rw [hy]
    have sz : ⟪y,zeroShift p α u⟫_ℝ=⟪u,u⟫_ℝ := by
      rw [← zero_shift_symm, hy, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial] at h
    rw [sy, sz] at h; nlinarith
  have d := discrim_le_zero q
  unfold discrim at d
  have hz : ⟪u,zeroShift p α u⟫_ℝ≤‖zeroShift p α‖*‖u‖^2 := by
    calc ⟪u,zeroShift p α u⟫_ℝ≤‖u‖*‖zeroShift p α u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖zeroShift p α‖*‖u‖) :=
          mul_le_mul_of_nonneg_left ((zeroShift p α).le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  have hyp : 0 ≤ ⟪y,u⟫_ℝ := by have := pos y; rwa [hy] at this
  rw [hy, real_inner_self_eq_norm_sq] at d
  have k1 : ‖u‖^2*‖u‖^2 ≤ ⟪u,zeroShift p α u⟫_ℝ*⟪y,u⟫_ℝ := by nlinarith [d]
  have k2 := mul_le_mul_of_nonneg_right hz hyp
  have k3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg ‖u‖)) hyp
  have : ‖u‖^2*‖u‖^2≤‖u‖^2*((‖realCollision p‖+α+1)*⟪u,y⟫_ℝ) := by
    rw [real_inner_comm]; nlinarith
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0|h0
  · rw [← h0]; have := odd_resolvent_nonneg p hα u; positivity
  · exact le_of_mul_le_mul_left this h0

/-- On odd vectors `C_α^{-1}b` is odd and `(𝔄+α)C_α^{-1}b=b`. -/
theorem odd_resolvent_odd {α : ℝ} (hα : 0≤α) {b : HR} (hb : normalPullR b=-b) :
    evenProj (oddResolvent p α b)=0 ∧
      realCollision p (oddResolvent p α b)+α • oddResolvent p α b=b := by
  have hy := shift_odd_resolvent p hα b
  generalize oddResolvent p α b=y at hy ⊢
  -- `P_+C_αy=(𝔄+α+1)P_+y`
  have hP : evenProj (zeroShift p α y)=realCollision p (evenProj y)+α • evenProj y+evenProj y := by
    rw [zero_shift_apply, map_add, map_add, map_smul, ← collision_even_proj,
      even_proj_of_even (even_proj_even y)]
  rw [hy, even_proj_odd hb] at hP
  have hz : evenProj y=0 := by
    have e := congrArg (fun t => ⟪evenProj y,t⟫_ℝ) hP
    simp only [inner_zero_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at e
    have := real_collision_nonneg p (evenProj y)
    have : ‖evenProj y‖^2=0 := by nlinarith [sq_nonneg ‖evenProj y‖]
    simpa using this
  refine ⟨hz, ?_⟩
  rw [zero_shift_apply, hz, add_zero] at hy
  exact hy

/-- **`C_α^{-1}=B_α` on odd vectors**, for `α>0`. -/
theorem odd_resolvent_eq {α : ℝ} (hα : 0<α) {b : HR} (hb : normalPullR b=-b) :
    oddResolvent p α b=realResolvent p hα b := by
  have h : shiftedCollision p α (oddResolvent p α b)=b := (odd_resolvent_odd p hα.le hb).2
  calc oddResolvent p α b=realResolvent p hα (shiftedCollision p α (oddResolvent p α b)) :=
        (resolvent_shifted p hα _).symm
    _ = _ := by rw [h]

/-- **`B_0=A_-^{-1}`**: on odd vectors `C_0^{-1}b` is odd and `𝔄C_0^{-1}b=b`. -/
theorem odd_resolvent_inverts {b : HR} (hb : normalPullR b=-b) :
    normalPullR (oddResolvent p 0 b)=-oddResolvent p 0 b ∧
      realCollision p (oddResolvent p 0 b)=b := by
  obtain ⟨h1, h2⟩ := odd_resolvent_odd p le_rfl hb
  refine ⟨?_, by simpa using h2⟩
  rw [even_proj_apply] at h1
  have := smul_eq_zero.1 h1
  rcases this with h|h
  · norm_num at h
  · exact (neg_eq_of_add_eq_zero_right h).symm

/-- `C_0^{-1}-C_α^{-1}=αC_α^{-1}C_0^{-1}`. -/
theorem odd_resolvent_sub {α : ℝ} (hα : 0≤α) (u : HR) :
    oddResolvent p 0 u-oddResolvent p α u=α • oddResolvent p α (oddResolvent p 0 u) := by
  have h0 := shift_odd_resolvent p le_rfl u
  have h1 := odd_resolvent_shift p hα (oddResolvent p 0 u)
  generalize oddResolvent p 0 u=y at h0 h1 ⊢
  have e : zeroShift p α y=u+α • y := by
    rw [zero_shift_apply] at h0 ⊢; rw [zero_smul, add_zero] at h0; rw [← h0]; abel
  rw [e, map_add, map_smul] at h1
  rw [sub_eq_iff_eq_add, add_comm]; exact h1.symm

/-- **Norm continuity at `α=0`:** `|⟨u,C_0^{-1}u⟩-⟨u,C_α^{-1}u⟩|≤α‖u‖²/m²`. -/
theorem odd_resolvent_close : ∃ m,0<m ∧ ∀ α,0≤α → ∀ u : HR,
    |⟪u,oddResolvent p 0 u⟫_ℝ-⟪u,oddResolvent p α u⟫_ℝ| ≤ α*‖u‖^2/m^2 := by
  obtain ⟨m,m0,hm⟩ := odd_resolvent_norm p
  refine ⟨m,m0,fun α hα u => ?_⟩
  rw [← inner_sub_right, odd_resolvent_sub p hα, inner_smul_right, abs_mul, abs_of_nonneg hα]
  have a := hm α hα (oddResolvent p 0 u)
  have b := hm 0 le_rfl u
  calc α*|⟪u,oddResolvent p α (oddResolvent p 0 u)⟫_ℝ|
      ≤ α*(‖u‖*(‖u‖/m/m)) := by
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hα
        exact mul_le_mul_of_nonneg_left (a.trans (div_le_div_of_nonneg_right b m0.le))
          (norm_nonneg _)
    _ = _ := by ring

end
end SlabHeat3D
