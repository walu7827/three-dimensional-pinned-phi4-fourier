import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M4: the finite minimization of Appendix B

Paper, technical.tex, "Finite minimization":

> Minimize over `q∈W` `‖q‖_+^2+δ_n^{-2}‖D_F+𝒦q‖_+^2`. The square root of the
> minimum is `sup_x |⟨x,D_F⟩|/(δ_n^2‖x‖_-^2+‖Π_W𝒦^*x‖_-^2)^{1/2}`. […] For the
> unique minimizer `q_F` set `D_cF=D_F+𝒦q_F`. Both depend linearly on `F`.
> Equation (weak) gives `‖q_F‖_++δ_n^{-1}‖D_cF‖_+≤C_ℓ‖F‖`.

We state it on an abstract finite-dimensional inner product space `V`. The
degree weight is an invertible self-adjoint `Λ` (`‖x‖_±=‖Λ^{±1}x‖`); `W` is
the range of an orthogonal projection `P` commuting with `Λ`; `K` stands for
`𝒦` on `W` (so only `K∘P` matters); `D` is the linear map `F↦D_F`.
The minimizer is given by its normal equation, which is all the bound uses.
-/

namespace SlabHeat3D.FiniteMin

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem sq_form {Λ : V →L[ℝ] V} (hΛa : adjoint Λ=Λ) (w : V) : ⟪Λ (Λ w), w⟫=‖Λ w‖^2 := by
  rw [← adjoint_inner_right,hΛa,real_inner_self_eq_norm_sq]

/-- The normal operator of the minimization, extended by the identity off `W`. -/
noncomputable def normalOp (K P Λ : V →L[ℝ] V) (δ : ℝ) : V →L[ℝ] V :=
  P.comp ((Λ.comp Λ+(δ⁻¹^2)•((adjoint K).comp (Λ.comp (Λ.comp K)))).comp P)+(1-P)

theorem normalOp_injective {K P Λ : V →L[ℝ] V} (hP : P.comp P=P) (hPa : adjoint P=P)
    (hΛa : adjoint Λ=Λ) (hΛ : Function.Injective Λ) (δ : ℝ) : Function.Injective (normalOp K P Λ δ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hPP (w : V) : P (P w)=P w := by simpa using congrArg (fun T => T w) hP
  -- the two components of `N v`
  have h1 : P (normalOp K P Λ δ v)=P ((Λ.comp Λ+(δ⁻¹^2)•((adjoint K).comp (Λ.comp (Λ.comp K)))) (P v)) := by
    simp [normalOp,hPP]
  have h2 : v-P v=0 := by
    have := congrArg (fun w => w-P w) hv
    simpa [normalOp,hPP,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using this
  have vP : P v=v := by rw [sub_eq_zero] at h2; exact h2.symm
  rw [hv,map_zero,vP] at h1
  -- pair with `v=Pv`
  have key : ⟪(Λ.comp Λ+(δ⁻¹^2)•((adjoint K).comp (Λ.comp (Λ.comp K)))) v, v⟫=0 := by
    have e : ⟪P ((Λ.comp Λ+(δ⁻¹^2)•((adjoint K).comp (Λ.comp (Λ.comp K)))) v), v⟫=
        ⟪(Λ.comp Λ+(δ⁻¹^2)•((adjoint K).comp (Λ.comp (Λ.comp K)))) v, P v⟫ := by
      conv_lhs => rw [← hPa]
      rw [adjoint_inner_left]
    rw [vP,← h1,inner_zero_left] at e
    exact e.symm
  have e1 : ⟪Λ (Λ v), v⟫=‖Λ v‖^2 := sq_form hΛa v
  have e2 : ⟪(adjoint K) (Λ (Λ (K v))), v⟫=‖Λ (K v)‖^2 := by
    rw [adjoint_inner_left,sq_form hΛa]
  simp only [add_apply,coe_comp',Function.comp_apply,coe_smul',Pi.smul_apply,inner_add_left,
    inner_smul_left,e1,e2] at key
  simp only [conj_trivial] at key
  have hm : 0 ≤ δ⁻¹^2*‖Λ (K v)‖^2 := by positivity
  have : ‖Λ v‖^2=0 := by nlinarith [sq_nonneg (‖Λ v‖)]
  have : Λ v=0 := by simpa using this
  exact hΛ (by rw [this,map_zero])

/-- **Finite minimization.** If `|⟨x,D_F⟩|≤C₀‖F‖(δ‖x‖_-+‖Π_W K^*x‖_-)` for
all `x` (the form of (weak)), there is a linear `F↦q_F∈W` with
`‖q_F‖_++δ^{-1}‖D_F+Kq_F‖_+≤2C₀‖F‖`. -/
theorem finite_min {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →ₗ[ℝ] V) (K P Λ Λi : V →L[ℝ] V) (hP : P.comp P=P) (hPa : adjoint P=P) (hΛa : adjoint Λ=Λ)
    (hΛi : Λi.comp Λ=1) (hc : Λ.comp P=P.comp Λ) {δ C₀ : ℝ} (hδ : 0<δ) (hC₀ : 0 ≤ C₀)
    (hweak : ∀ f x,|⟪x, D f⟫| ≤ C₀*‖f‖*(δ*‖Λi x‖+‖Λi (P (adjoint K x))‖)) :
    ∃ Q : E →ₗ[ℝ] V,∀ f,P (Q f)=Q f ∧ ‖Λ (Q f)‖+δ⁻¹*‖Λ (D f+K (Q f))‖ ≤ 2*C₀*‖f‖ := by
  have hLi (w : V) : Λi (Λ w)=w := by simpa using congrArg (fun T => T w) hΛi
  have hΛinj : Function.Injective Λ := fun a b h => by
    have := congrArg Λi h
    rwa [hLi,hLi] at this
  have hPP (w : V) : P (P w)=P w := by simpa using congrArg (fun T => T w) hP
  have hPΛ (w : V) : Λ (P w)=P (Λ w) := by simpa using congrArg (fun T => T w) hc
  set N := normalOp K P Λ δ
  have inj : Function.Injective (N : V →ₗ[ℝ] V) := normalOp_injective hP hPa hΛa hΛinj δ
  have bij : Function.Bijective (N : V →ₗ[ℝ] V) := ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let e := LinearEquiv.ofBijective (N : V →ₗ[ℝ] V) bij
  let R : V →ₗ[ℝ] V := ((-(δ⁻¹^2))•(P.comp ((adjoint K).comp (Λ.comp Λ))) : V →L[ℝ] V)
  have Rdef (z : V) : R z=-(δ⁻¹^2)•P (adjoint K (Λ (Λ z))) := by simp [R]
  refine ⟨(e.symm : V →ₗ[ℝ] V) ∘ₗ R ∘ₗ D,fun f => ?_⟩
  set q := e.symm (R (D f)) with hq
  have Nq : N q=R (D f) := e.apply_symm_apply (R (D f))
  have RP : P (R (D f))=R (D f) := by rw [Rdef,map_smul,hPP]
  -- `q∈W`
  have qP : P q=q := by
    have h := congrArg (fun w => w-P w) Nq
    simp only [N,normalOp,add_apply,coe_comp',Function.comp_apply,coe_sub',Pi.sub_apply,one_apply,
      map_add,map_sub,hPP,RP,sub_self] at h
    have : q-P q=0 := by rw [← h]; abel
    rw [sub_eq_zero] at this; exact this.symm
  -- the normal equation `Λ²q=-P K^*x`, `x=δ^{-2}Λ²r`
  set r := D f+K q
  set x := (δ⁻¹^2)•Λ (Λ r)
  have normal : Λ (Λ q)=-P (adjoint K x) := by
    have h := congrArg P Nq
    simp only [N,normalOp,add_apply,coe_comp',Function.comp_apply,coe_sub',Pi.sub_apply,one_apply,
      map_add,map_sub,hPP,sub_self,add_zero,RP,qP,coe_smul',Pi.smul_apply,map_smul] at h
    rw [Rdef] at h
    have hΛq : P (Λ (Λ q))=Λ (Λ q) := by rw [← hPΛ,← hPΛ,qP]
    rw [hΛq] at h
    simp only [x,r,map_smul,map_add]
    rw [← sub_eq_zero]
    have : Λ (Λ q)+(δ⁻¹^2)•P (adjoint K (Λ (Λ (K q))))-(-(δ⁻¹^2)•P (adjoint K (Λ (Λ (D f)))))=0 := by
      rw [h]; abel
    rw [← this]; simp only [smul_add,neg_smul]; abel
  -- the value of the pairing
  have ex : ⟪x, D f⟫=‖Λ q‖^2+(δ⁻¹*‖Λ r‖)^2 := by
    have Df : D f=r-K q := by simp [r]
    have a1 : ⟪x, r⟫=(δ⁻¹*‖Λ r‖)^2 := by
      simp only [x,inner_smul_left,conj_trivial]
      rw [sq_form hΛa]; ring
    have a2 : ⟪x, K q⟫=-‖Λ q‖^2 := by
      have hx : P (adjoint K x)=-Λ (Λ q) := by rw [normal,neg_neg]
      calc ⟪x, K q⟫=⟪adjoint K x, q⟫ := (adjoint_inner_left K q x).symm
        _ = ⟪adjoint K x, P q⟫ := by rw [qP]
        _ = ⟪P (adjoint K x), q⟫ := by rw [← adjoint_inner_left,hPa]
        _ = -‖Λ q‖^2 := by rw [hx,inner_neg_left,sq_form hΛa]
    rw [Df,inner_sub_right,a1,a2]; ring
  have nx : δ*‖Λi x‖=δ⁻¹*‖Λ r‖ := by
    have : Λi x=(δ⁻¹^2)•Λ r := by
      simp only [x,map_smul,hLi]
    rw [this,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp
  have nq : ‖Λi (P (adjoint K x))‖=‖Λ q‖ := by
    have : P (adjoint K x)=-Λ (Λ q) := by rw [normal,neg_neg]
    rw [this,map_neg,norm_neg,hLi]
  have w := hweak f x
  rw [nx,nq,ex] at w
  refine ⟨qP,?_⟩
  set a := ‖Λ q‖
  set b := δ⁻¹*‖Λ r‖
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := by positivity
  have hJ : a^2+b^2 ≤ C₀*‖f‖*(a+b) := by rw [add_comm a b]; exact (le_abs_self _).trans w
  have s2 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  by_cases hab : a+b=0
  · have : 0 ≤ C₀*‖f‖ := by positivity
    show a+b ≤ 2*C₀*‖f‖
    rw [hab]; linarith
  have hpos : 0<a+b := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  show a+b ≤ 2*C₀*‖f‖
  nlinarith

/-! ### The polynomial `p_n` and the residual `z_n`

Paper: "Now take `F=(K_e+Π_2D_c)^{-1}B`, `p_n=F+q_F`, `z_n=-(1-Π_2)D_cF`. By
(stable) and a Neumann series `‖F‖≤C_ℓ` even though `‖B‖` grows. Substitution
gives (p)." -/

theorem orth_proj_norm_le {Pr : V →L[ℝ] V} (hPr : Pr.comp Pr=Pr) (hPra : adjoint Pr=Pr) (w : V) :
    ‖Pr w‖ ≤ ‖w‖ ∧ ‖w-Pr w‖ ≤ ‖w‖ := by
  have hPP : Pr (Pr w)=Pr w := by simpa using congrArg (fun T => T w) hPr
  have o : ⟪Pr w, w-Pr w⟫=0 := by
    rw [← adjoint_inner_right,hPra,map_sub,hPP,sub_self,inner_zero_right]
  have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Pr w) (w-Pr w) o
  rw [add_sub_cancel] at pyth
  constructor
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [sq_nonneg (‖w-Pr w‖)])
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [sq_nonneg (‖Pr w‖)])

/-- **Construction of `p_n`, `z_n` from (stable) and (weak).** `Kg` is the
generator on `Π₂⊕W`, `Ke` the quadratic matrix with inverse `S` on `ran Π₂`,
`‖S‖,‖SB‖≤C₁`. With `D_F=(Kg-Ke)F` satisfying (weak) and `δ` small there are
`p=F+q_F` (`F∈ran Π₂`, `q_F∈W`) and `z` with `B-Kg p=z`, `Π₂z=0`,
`‖p‖≤2C₁(1+2C₀)` and `‖z‖≤4C₀C₁δ`. -/
theorem poisson_construct (Kg Ke S Pr P Λ Λi : V →L[ℝ] V) (B : V)
    (hPr : Pr.comp Pr=Pr) (hPra : adjoint Pr=Pr) (hP : P.comp P=P) (hPa : adjoint P=P)
    (hΛa : adjoint Λ=Λ) (hΛi : Λi.comp Λ=1) (hc : Λ.comp P=P.comp Λ) (hΛ1 : ∀ v,‖v‖ ≤ ‖Λ v‖)
    (hKe : Pr.comp Ke=Ke) (hSK : ∀ v,Pr v=v → S (Ke v)=v) {C₀ C₁ δ : ℝ} (hC₀ : 0 ≤ C₀)
    (hS : ‖S‖ ≤ C₁) (hSB : ‖S B‖ ≤ C₁) (hB : Pr B=B) (hδ : 0<δ) (hδs : δ*(4*C₀*C₁) ≤ 1)
    (hweak : ∀ f,Pr f=f → ∀ x,|⟪x, Kg f-Ke f⟫| ≤ C₀*‖f‖*(δ*‖Λi x‖+‖Λi (P (adjoint Kg x))‖)) :
    ∃ F q z : V,Pr F=F ∧ P q=q ∧ B-Kg (F+q)=z ∧ Pr z=0 ∧ ‖F+q‖ ≤ 2*C₁*(1+2*C₀) ∧ ‖z‖ ≤ 4*C₀*C₁*δ := by
  have hPP (w : V) : Pr (Pr w)=Pr w := by simpa using congrArg (fun T => T w) hPr
  have hPrK (w : V) : Pr (Ke w)=Ke w := by simpa using congrArg (fun T => T w) hKe
  have C₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hS
  -- the residual map `F↦D_F` on `ran Π₂`
  let D : V →ₗ[ℝ] V := ((Kg-Ke).comp Pr : V →L[ℝ] V)
  have hD : ∀ f x,|⟪x, D f⟫| ≤ C₀*‖f‖*(δ*‖Λi x‖+‖Λi (P (adjoint Kg x))‖) := by
    intro f x
    have h := hweak (Pr f) (hPP f) x
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (orth_proj_norm_le hPr hPra f).1 hC₀) (by positivity))
  obtain ⟨Q,hQ⟩ := finite_min D Kg P Λ Λi hP hPa hΛa hΛi hc hδ hC₀ hD
  -- `D_c F=D_F+Kg q_F` and its bound
  let Dc : V →ₗ[ℝ] V := D+(Kg : V →ₗ[ℝ] V) ∘ₗ Q
  have hDc (f : V) : ‖Dc f‖ ≤ 2*C₀*δ*‖f‖ := by
    have h := (hQ f).2
    have h1 : δ⁻¹*‖Λ (D f+Kg (Q f))‖ ≤ 2*C₀*‖f‖ := le_trans (le_add_of_nonneg_left (norm_nonneg _)) h
    have h2 : ‖Dc f‖ ≤ ‖Λ (D f+Kg (Q f))‖ := hΛ1 _
    have h3 : ‖Λ (D f+Kg (Q f))‖ ≤ δ*(2*C₀*‖f‖) := by
      calc ‖Λ (D f+Kg (Q f))‖=δ*(δ⁻¹*‖Λ (D f+Kg (Q f))‖) := by field_simp
        _ ≤ δ*(2*C₀*‖f‖) := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith
  have hQb (f : V) : ‖Q f‖ ≤ 2*C₀*‖f‖ :=
    (hΛ1 _).trans (le_trans (le_add_of_nonneg_right (by positivity)) (hQ f).2)
  -- solve `Ke F+Π₂D_cF=B` on `ran Π₂`
  let T : V →ₗ[ℝ] V := (Ke : V →ₗ[ℝ] V) ∘ₗ (Pr : V →ₗ[ℝ] V)+(Pr : V →ₗ[ℝ] V) ∘ₗ Dc ∘ₗ (Pr : V →ₗ[ℝ] V)+
    (LinearMap.id-(Pr : V →ₗ[ℝ] V))
  have small (v : V) (hv : Pr v=v) : ‖S (Pr (Dc v))‖ ≤ 1/2*‖v‖ := by
    calc ‖S (Pr (Dc v))‖ ≤ C₁*‖Dc v‖ :=
          (S.le_opNorm _).trans (mul_le_mul hS (orth_proj_norm_le hPr hPra _).1 (norm_nonneg _) C₁0)
      _ ≤ C₁*(2*C₀*δ*‖v‖) := mul_le_mul_of_nonneg_left (hDc v) C₁0
      _ = (δ*(4*C₀*C₁))*(1/2*‖v‖) := by ring
      _ ≤ 1*(1/2*‖v‖) := mul_le_mul_of_nonneg_right hδs (by positivity)
      _ = 1/2*‖v‖ := one_mul _
  have Tinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have e1 := congrArg (fun w => w-Pr w) hv
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.sub_apply,
      LinearMap.id_apply,map_add,map_sub,hPP,hPrK,sub_self,map_zero] at e1
    have vP : Pr v=v := by
      have : v-Pr v=0 := by rw [← e1]; abel
      rw [sub_eq_zero] at this; exact this.symm
    have e2 := congrArg Pr hv
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.sub_apply,
      LinearMap.id_apply,map_add,map_sub,hPP,hPrK,sub_self,add_zero,map_zero,vP] at e2
    have : v=-S (Pr (Dc v)) := by
      have h := congrArg S e2
      rw [map_add,hSK v vP,map_zero] at h
      rw [← sub_eq_zero,sub_neg_eq_add]; exact h
    have b := small v vP
    rw [← norm_neg,← this] at b
    have : ‖v‖=0 := by linarith [norm_nonneg v]
    exact norm_eq_zero.mp this
  obtain ⟨F,hF⟩ := (LinearMap.injective_iff_surjective.mp Tinj) B
  have FP : Pr F=F := by
    have e1 := congrArg (fun w => w-Pr w) hF
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.sub_apply,
      LinearMap.id_apply,map_add,map_sub,hPP,hPrK,sub_self,hB] at e1
    have : F-Pr F=0 := by rw [← e1]; abel
    rw [sub_eq_zero] at this; exact this.symm
  have eqF : Ke F+Pr (Dc F)=B := by
    have e2 := congrArg Pr hF
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.sub_apply,
      LinearMap.id_apply,map_add,map_sub,hPP,hPrK,sub_self,add_zero,FP,hB] at e2
    exact e2
  have Fb : ‖F‖ ≤ 2*C₁ := by
    have h : F=S B-S (Pr (Dc F)) := by
      rw [← eqF,map_add,hSK F FP]; abel
    have : ‖F‖ ≤ C₁+1/2*‖F‖ := by
      calc ‖F‖=‖S B-S (Pr (Dc F))‖ := congrArg norm h
        _ ≤ ‖S B‖+‖S (Pr (Dc F))‖ := norm_sub_le _ _
        _ ≤ C₁+1/2*‖F‖ := add_le_add hSB (small F FP)
    linarith
  refine ⟨F,Q F,-(Dc F-Pr (Dc F)),FP,(hQ F).1,?_,?_,?_,?_⟩
  · have : Dc F=Kg F-Ke F+Kg (Q F) := by simp [Dc,D,FP]
    rw [← eqF,this]; simp only [map_add,map_sub]; abel
  · rw [map_neg,map_sub,hPP,sub_self,neg_zero]
  · calc ‖F+Q F‖ ≤ ‖F‖+2*C₀*‖F‖ := (norm_add_le _ _).trans (add_le_add le_rfl (hQb F))
      _ = (1+2*C₀)*‖F‖ := by ring
      _ ≤ (1+2*C₀)*(2*C₁) := mul_le_mul_of_nonneg_left Fb (by positivity)
      _ = 2*C₁*(1+2*C₀) := by ring
  · rw [norm_neg]
    calc ‖Dc F-Pr (Dc F)‖ ≤ ‖Dc F‖ := (orth_proj_norm_le hPr hPra _).2
      _ ≤ 2*C₀*δ*‖F‖ := hDc F
      _ ≤ 2*C₀*δ*(2*C₁) := mul_le_mul_of_nonneg_left Fb (by positivity)
      _ = 4*C₀*C₁*δ := by ring

end SlabHeat3D.FiniteMin
