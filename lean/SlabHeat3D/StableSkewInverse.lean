import SlabHeat3D.StableChain

/-! # M3, the proof of (stable): `K₀^{-1}E` from the block bounds

Paper (Lemma le:gap-face): "each four-dimensional block of `K_0^{-1}` has
norm at most `CN^2/(tm)≤C_{θ_*}N`, and `E` commutes with `K_0`." The block
bounds are proved a priori on the range of `E` (`gap_face_blocks`):
`‖y‖≤a‖K y‖` and `‖B y‖≤b‖K y‖` for `y=Ey`. On a finite dimensional space
this defines `S=K^{-1}E`: `K` is injective on the range of `E`, which it
preserves. Then `S K=E`, `S E=S`, `S^*=-S` (since `K` is skew and `E` an
orthogonal projection), `‖S‖≤a` and `‖BS‖≤b`, the input of `stable_chain`.
-/

namespace SlabHeat3D
open scoped InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [FiniteDimensional ℝ V] in
theorem skew_pair {K : V →L[ℝ] V} (hK : ∀ v,⟪v,K v⟫_ℝ=0) (x y : V) : ⟪x,K y⟫_ℝ=-⟪K x,y⟫_ℝ := by
  have h := hK (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hK x,hK y,real_inner_comm (K x) y] at h
  linarith

omit [FiniteDimensional ℝ V] in
theorem proj_norm_le {E : V →L[ℝ] V} (hE : E.comp E=E) (hEs : ∀ v w,⟪E v,w⟫_ℝ=⟪v,E w⟫_ℝ) (v : V) :
    ‖E v‖ ≤ ‖v‖ := by
  have h : ‖E v‖^2=⟪v,E v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,hEs,← ContinuousLinearMap.comp_apply,hE]
  have c := real_inner_le_norm v (E v)
  rw [← h] at c
  by_cases z : ‖E v‖=0
  · rw [z]; exact norm_nonneg _
  · have p : 0<‖E v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    nlinarith

/-- **`S=K^{-1}E`.** -/
theorem skew_inverse_window {K E : V →L[ℝ] V} (B : V →L[ℝ] W) (hK : ∀ v,⟪v,K v⟫_ℝ=0)
    (hE : E.comp E=E) (hEs : ∀ v w,⟪E v,w⟫_ℝ=⟪v,E w⟫_ℝ) (hKE : K.comp E=E.comp K) {a b : ℝ}
    (low : ∀ v,‖E v‖ ≤ a*‖K (E v)‖) (bnd : ∀ v,‖B (E v)‖ ≤ b*‖K (E v)‖) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ S : V →L[ℝ] V,S.comp K=E ∧ S.comp E=S ∧ ContinuousLinearMap.adjoint S=-S ∧ ‖S‖ ≤ a ∧
      ‖B.comp S‖ ≤ b := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have EE (v : V) : E (E v)=E v := by rw [← ContinuousLinearMap.comp_apply,hE]
  have KE (v : V) : K (E v)=E (K v) := by
    rw [← ContinuousLinearMap.comp_apply,hKE,ContinuousLinearMap.comp_apply]
  -- `Φ=KE+(1-E)` is injective
  let Φ : V →ₗ[ℝ] V := K.toLinearMap ∘ₗ E.toLinearMap+(LinearMap.id-E.toLinearMap)
  have Φa (v : V) : Φ v=K (E v)+(v-E v) := rfl
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    rw [Φa] at hv
    have h1 : E (K (E v)+(v-E v))=0 := by rw [hv,map_zero]
    rw [map_add,map_sub,EE,sub_self,add_zero,← KE,EE] at h1
    have h2 : E v=0 := by
      have := low v; rw [h1,norm_zero,mul_zero] at this; exact norm_le_zero_iff.mp this
    rw [h2,map_zero,zero_add,sub_zero] at hv
    exact hv
  let e := LinearEquiv.ofInjectiveEndo Φ inj
  have ee (v : V) : Φ (e.symm v)=v := by
    have := e.apply_symm_apply v; exact this
  let S : V →L[ℝ] V := LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ E.toLinearMap)
  have Sa (v : V) : S v=e.symm (E v) := rfl
  -- `Sv` lies in the range of `E` and `K(Sv)=Ev`
  have rng (v : V) : E (S v)=S v ∧ K (S v)=E v := by
    have hx : K (E (S v))+(S v-E (S v))=E v := by rw [← Φa,Sa]; exact ee _
    have h1 := congrArg E hx
    simp only [map_add,map_sub,EE,sub_self,add_zero,← KE] at h1
    have h2 : S v-E (S v)=0 := by
      rw [h1] at hx
      exact add_left_cancel (a:=E v) (by rw [add_zero]; exact hx)
    have h3 : E (S v)=S v := (sub_eq_zero.mp h2).symm
    refine ⟨h3,?_⟩
    rw [← h3]; exact h1
  have SK : S.comp K=E := by
    ext v
    rw [ContinuousLinearMap.comp_apply,Sa]
    have : Φ (E v)=E (K v) := by rw [Φa,EE,sub_self,add_zero,KE]
    rw [← this]; exact e.symm_apply_apply (E v)
  have SE : S.comp E=S := by
    ext v; rw [ContinuousLinearMap.comp_apply,Sa,Sa,EE]
  have Sn (v : V) : ‖S v‖ ≤ a*‖v‖ := by
    obtain ⟨r1,r2⟩ := rng v
    have := low (S v)
    rw [r1,r2] at this
    exact this.trans (mul_le_mul_of_nonneg_left (proj_norm_le hE hEs v) ha)
  have BSn (v : V) : ‖B (S v)‖ ≤ b*‖v‖ := by
    obtain ⟨r1,r2⟩ := rng v
    have := bnd (S v)
    rw [r1,r2] at this
    exact this.trans (mul_le_mul_of_nonneg_left (proj_norm_le hE hEs v) hb)
  have skew : ContinuousLinearMap.adjoint S=-S := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    obtain ⟨x1,x2⟩ := rng x
    obtain ⟨y1,y2⟩ := rng y
    rw [ContinuousLinearMap.neg_apply,inner_neg_left]
    calc -⟪S x,y⟫_ℝ=-⟪E (S x),y⟫_ℝ := by rw [x1]
      _ = -⟪S x,E y⟫_ℝ := by rw [hEs]
      _ = -⟪S x,K (S y)⟫_ℝ := by rw [y2]
      _ = ⟪K (S x),S y⟫_ℝ := by rw [skew_pair hK]; ring
      _ = ⟪E x,S y⟫_ℝ := by rw [x2]
      _ = ⟪x,E (S y)⟫_ℝ := hEs _ _
      _ = ⟪x,S y⟫_ℝ := by rw [y1]
  refine ⟨S,SK,SE,skew,?_,?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ ha Sn
  · exact ContinuousLinearMap.opNorm_le_bound _ hb fun v => by
      rw [ContinuousLinearMap.comp_apply]; exact BSn v

end SlabHeat3D
