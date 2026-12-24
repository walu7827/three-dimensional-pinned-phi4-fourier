import SlabHeat3D.M4RetLeg3W

/-!
# M4, le:dir-return, second line: one leg of the weighted return against the cut periodic return

directional.tex, proof of le:dir-return: "the completed kernel is the one-leg matrix `T_ret` in
which the entrywise cube is replaced by `(a_l^*SU(t')a_p)^3` ... Below `T_*` change the marked leg
to bare periodic propagation and freeze `x`". For a weight `S` close in operator norm to
`∑_rφ_r(x)P_r`, the integrated open kernel `∫_0^TK(SU(t))U(t)^Tdt` on leg `i` is
`∑_{\vec r}φ_{r_0}φ_{r_1}φ_{r_2}(x)·C_3^T(τ_{r_l})` (`cut3`) up to: the weight's distance from
`∑φ_rP_r`, the position commutators `O(L/n)` (`kerM_freeze`, `root_posMul`), and the three-link
open/torus comparison (`retW3_int`) (`ret2_leg`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The entry `A ↦ A_{xy}` as a continuous linear map. -/
def entryL (x y : J) : Matrix J J ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Left multiplication `X ↦ AX` as a continuous linear map. -/
def mulL (A : Matrix J J ℝ) : Matrix J J ℝ →L[ℝ] Matrix J J ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => A*X
      map_add' := fun X Y => Matrix.mul_add _ _ _
      map_smul' := fun c X => Matrix.mul_smul _ _ _ }

theorem mat_iint_apply {F : ℝ → Matrix J J ℝ} (hF : Continuous F) (a b : ℝ) (x y : J) :
    (∫ t in a..b,F t) x y=∫ t in a..b,F t x y :=
  ((entryL x y).intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

theorem mat_iint_mul (A : Matrix J J ℝ) {F : ℝ → Matrix J J ℝ} (hF : Continuous F) (a b : ℝ) :
    (∫ t in a..b,A*F t)=A*∫ t in a..b,F t :=
  (mulL A).intervalIntegral_comp_comm (hF.intervalIntegrable a b)

theorem posJ_mul3 (f g h : ℝ → ℝ) :
    posJ (n:=n) (M:=M) (fun x => f x*g x*h x)=posJ f*posJ g*posJ h := by
  simp only [posJ_diag,diagonal_mul_diagonal]

theorem lineM_sub (A : Matrix I I ℝ) (X Y : Matrix J J ℝ) : lineM A X-lineM A Y=lineM A (X-Y) := by
  simp only [lineM,Matrix.mul_sub,Matrix.sub_mul]

/-- **Changing the weight** inside the kernel, the propagation fixed. -/
theorem retW_wdiff {A : Matrix I I ℝ} {S S₁ E : Matrix J J ℝ} {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hA : ‖A‖ ≤ a) (hS : ‖S‖ ≤ σ) (hS₁ : ‖S₁‖ ≤ σ) (hE : ‖E‖ ≤ 1) :
    ‖kerM A (S*E)*Eᵀ-kerM A (S₁*E)*Eᵀ‖ ≤ 3*(a^2*σ)^2*(a^2*‖S-S₁‖) := by
  have hX : ‖S*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hY : ‖S₁*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS₁ hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hL : ‖lineM A (S*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hX (norm_nonneg _) (by positivity))
  have hL' : ‖lineM A (S₁*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hY (norm_nonneg _) (by positivity))
  have hd : ‖lineM A (S*E)-lineM A (S₁*E)‖ ≤ a^2*‖S-S₁‖ := by
    rw [lineM_sub,← Matrix.sub_mul]
    refine (line_norm _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) ?_ (norm_nonneg _) (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE)
  rw [← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]
  refine (mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_
  rw [ker_sub]
  refine (sandwich_norm _).trans ((cube_diff _ _).trans ?_)
  have q : 0 ≤ a^2*σ := by positivity
  have := mul_le_mul hL hL' (norm_nonneg _) q
  have p : ‖lineM A (S*E)‖^2+‖lineM A (S*E)‖*‖lineM A (S₁*E)‖+‖lineM A (S₁*E)‖^2 ≤ 3*(a^2*σ)^2 := by
    nlinarith [norm_nonneg (lineM A (S*E)),norm_nonneg (lineM A (S₁*E))]
  rw [mul_comm (3*(a^2*σ)^2)]
  exact mul_le_mul hd p (by positivity) ((norm_nonneg _).trans hd)

set_option maxHeartbeats 4000000 in
/-- **One leg of the weighted return against the cut periodic three-link return.** -/
theorem ret2_leg {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q t0 La : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0<t0 ∧ 0 ≤ La ∧ ∀ (n M : ℕ) [NeZero M],0<n →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ)
      (P : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (τ : ι → Bool → SlabWave → ℂ)
      (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {L G σ₁ : ℝ},0 ≤ L → 0 ≤ G → 0 ≤ σ₁ →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,‖posJ (n:=n) (M:=M) (φ r)‖ ≤ G) → (∀ r,‖posMul (n:=n) (M:=M) (φ r)‖ ≤ G) →
      (∀ r,‖P r‖ ≤ σ) → (∀ r,‖polMat (sampleC (n:=n) (M:=M) (τ r))‖ ≤ σ) →
      (∀ r (k : ℕ),‖(P r-polMat (sampleC (n:=n) (M:=M) (τ r)))*farP k‖ ≤ Qs*Real.exp (-cs*k)) →
      (∀ r (k' k : ℕ),k' ≤ k → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*P r*farP k‖ ≤
        Qs*Real.exp (-cs*((k:ℝ)-k'))) →
      ‖S‖ ≤ σ₁ → ‖∑ r,posJ (φ r)*P r‖ ≤ σ₁ →
      ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T → ∀ (R : ℕ) {j : ℕ} (i : Fin j)
      (Y : Ten (SlabCoord (Site n M)) j),
      ‖legOp ((∫ t in (0:ℝ)..T,kerM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (S*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
          (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ)-
          ∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*cut3 ν (fun l => τ (r l)) T) i Y‖ ≤
        T*(3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S-∑ r,posJ (φ r)*P r‖)+
          (Fintype.card ι*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card ι*G*((1/ν)^2*σ))^2))*‖Y‖+
        (Fintype.card ι:ℝ)^3*G^3*(T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Y‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i Y‖)) := by
  obtain ⟨K,c,Q,hK,hc,hQ,hint⟩ := retW3_int hν hσ hQs hcs
  obtain ⟨t0,ht0,La,hLa,hdec⟩ := roots_decay215 hν
  refine ⟨K,c,Q,t0,La,hK,hc,hQ,ht0,hLa.le,?_⟩
  intro n M _ hn ι _ _ φ P τ S L G σ₁ hL hG hσ₁ hφ hPJ hPM hP hP' hPf hPc hS hS₁ ε hε hs T hT R j i Y
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set a := 1/ν
  have ha : 0 ≤ a := by positivity
  have hA : ‖U⁻¹‖ ≤ a := hinv_norm hν hε hs
  have hsym : Uᵀ=U := hroot_symm hν zero_le_one hε hs
  set S₁ := ∑ r,posJ (φ r)*P r
  set Lc := (L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3
  have hLc : 0 ≤ Lc := by positivity
  set B := Fintype.card ι*G*(a^2*σ)
  set Φ : (Fin 3 → ι) → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    fun r => posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
  set F0 : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    fun t => kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ
  set Ko : (Fin 3 → ι) → ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    fun r t => kerM3 U⁻¹ (fun l => P (r l)*oneLegMat U t)*(oneLegMat U t)ᵀ
  set Kp : (Fin 3 → ι) → ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    fun r t => kerM3 (bareRoot ν n M)⁻¹ (fun l => polMat (sampleC (n:=n) (M:=M) (τ (r l)))*perMat ν n M t)*
      (perMat ν n M t)ᵀ
  set F2 : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := fun t => ∑ r,Φ r*Ko r t
  have cF0 : Continuous F0 := mcont_continuous (retW_mcont _ S (oneLeg_mcont U))
  have cKo : ∀ r,Continuous (Ko r) := fun r => mcont_continuous (retW3_mcont _ _ (oneLeg_mcont U))
  have cKp : ∀ r,Continuous (Kp r) := fun r => mcont_continuous (retW3_mcont _ _ (perMat_mcont ν))
  have cF2 : Continuous F2 := continuous_finset_sum _ fun r _ => continuous_const.mul (cKo r)
  -- the pointwise freezing bound
  set C1 := 3*(a^2*σ₁)^2*(a^2*‖S-S₁‖)+(Fintype.card ι*(Lc*σ*a))*(3*B^2)
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) T,‖F0 t-F2 t‖ ≤ C1 := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    have hE : ‖oneLegMat U t‖ ≤ 1 := oneLeg_norm hsym ht.1.le
    have h1 := retW_wdiff (A:=U⁻¹) (E:=oneLegMat U t) ha hσ₁ hA hS hS₁ hE
    have hcomm : ∀ r,‖posMul (φ r)*U⁻¹-U⁻¹*posMul (φ r)‖ ≤ Lc := fun r =>
      root_posMul U⁻¹ hLa.le ht0 (fun x y => (hdec n M hε hs x y).2) hL (hφ r) hn
    have hPE : ∀ r,‖P r*oneLegMat U t‖ ≤ σ := fun r =>
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hP r) hE (norm_nonneg _) hσ).trans_eq (mul_one _))
    have hB : ‖∑ r,lineM U⁻¹ (posJ (φ r)*(P r*oneLegMat U t))‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun r _ => (line_norm _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2)
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hPJ r) (hPE r) (norm_nonneg _) hG)) (norm_nonneg _)
        (by positivity))).trans (le_of_eq ?_)
      rw [sum_const,card_univ,nsmul_eq_mul]; ring
    have hB' : ‖∑ r,posMul (φ r)*lineM U⁻¹ (P r*oneLegMat U t)‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun r _ => (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hPM r)
        ((line_norm _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) (hPE r) (norm_nonneg _)
          (by positivity))) (norm_nonneg _) hG)).trans (le_of_eq ?_)
      rw [sum_const,card_univ,nsmul_eq_mul]; ring
    have h2 := kerM_freeze U⁻¹ φ P (oneLegMat U t) hB hB'
    have h2' : (∑ r,‖posMul (φ r)*U⁻¹-U⁻¹*posMul (φ r)‖*‖P r*oneLegMat U t‖*‖U⁻¹‖)*(3*B^2) ≤
        (Fintype.card ι*(Lc*σ*a))*(3*B^2) := by
      refine mul_le_mul_of_nonneg_right ((sum_le_sum fun r _ => mul_le_mul (mul_le_mul (hcomm r) (hPE r)
        (norm_nonneg _) hLc) hA (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)) (by positivity)
      rw [sum_const,card_univ,nsmul_eq_mul]
    have e : F0 t-F2 t=(kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ-kerM U⁻¹ (S₁*oneLegMat U t)*(oneLegMat U t)ᵀ)+
        (kerM U⁻¹ (S₁*oneLegMat U t)-∑ r,Φ r*kerM3 U⁻¹ (fun l => P (r l)*oneLegMat U t))*(oneLegMat U t)ᵀ := by
      simp only [F0,F2,Ko,Matrix.sub_mul,Matrix.sum_mul,Matrix.mul_assoc]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    exact (mul_le_of_le_one_right (norm_nonneg _) hE).trans (h2.trans h2')
  have hI1 : ‖∫ t in (0:ℝ)..T,(F0 t-F2 t)‖ ≤ C1*T := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [sub_zero,abs_of_nonneg hT] at this
  -- the integral identity
  have hcut : ∀ r : Fin 3 → ι,cut3 ν (fun l => τ (r l)) T=∫ t in (0:ℝ)..T,Kp r t := by
    intro r; ext x y; rw [mat_iint_apply (cKp r)]; rfl
  have hid : (∫ t in (0:ℝ)..T,F0 t)-∑ r,Φ r*cut3 ν (fun l => τ (r l)) T=
      (∫ t in (0:ℝ)..T,(F0 t-F2 t))+∑ r,Φ r*∫ t in (0:ℝ)..T,(Ko r t-Kp r t) := by
    rw [intervalIntegral.integral_sub (cF0.intervalIntegrable _ _) (cF2.intervalIntegrable _ _)]
    have h2 : (∫ t in (0:ℝ)..T,F2 t)=∑ r,Φ r*∫ t in (0:ℝ)..T,Ko r t := by
      simp only [F2]
      rw [intervalIntegral.integral_finset_sum (f:=fun r t => Φ r*Ko r t) fun r _ =>
        (continuous_const.mul (cKo r)).intervalIntegrable _ _]
      exact sum_congr rfl fun r _ => mat_iint_mul _ (cKo r) _ _
    have h3 : ∀ r,(∫ t in (0:ℝ)..T,(Ko r t-Kp r t))=(∫ t in (0:ℝ)..T,Ko r t)-∫ t in (0:ℝ)..T,Kp r t := fun r =>
      intervalIntegral.integral_sub ((cKo r).intervalIntegrable _ _) ((cKp r).intervalIntegrable _ _)
    simp only [h2,h3,hcut,Matrix.mul_sub,sum_sub_distrib]; abel
  have hF0 : (∫ t in (0:ℝ)..T,kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ)=∫ t in (0:ℝ)..T,F0 t := rfl
  rw [hF0,hid,legOp_add,ContinuousLinearMap.add_apply,legOp_sum,ContinuousLinearMap.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ((legOp_opn _ i Y).trans ?_) ?_)
  · have := mul_le_mul_of_nonneg_right hI1 (norm_nonneg Y)
    nlinarith [norm_nonneg Y]
  · have hΦ : ∀ r,‖Φ r‖ ≤ G^3 := by
      intro r
      simp only [Φ]
      rw [posJ_mul3]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have := mul_le_mul (hPJ (r 0)) (hPJ (r 1)) (norm_nonneg _) hG
      calc _ ≤ G*G*G := mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans this) (hPJ (r 2)) (norm_nonneg _) (by positivity)
        _ = G^3 := by ring
    set Bd := T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Y‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i Y‖)
    have hr : ∀ r : Fin 3 → ι,‖legOp (Φ r*∫ t in (0:ℝ)..T,(Ko r t-Kp r t)) i Y‖ ≤ G^3*Bd := by
      intro r
      rw [← legOp_mul,ContinuousLinearMap.comp_apply]
      refine (legOp_opn _ i _).trans (mul_le_mul (hΦ r) ?_ (norm_nonneg _) (by positivity))
      exact hint n M (fun l => P (r l)) (fun l => polMat (sampleC (τ (r l)))) (fun l => hP (r l))
        (fun l => hP' (r l)) (fun l k => hPf (r l) k) (fun l k' k h => hPc (r l) k' k h) hε hs hT R i Y
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => hr r).trans (le_of_eq ?_))
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring

/-- **The pairing of one leg**: the integrated weighted return against the frozen readout
`∑_{\vec r}⟨φ_{\vec r}Y,[\frac16ρ^T_{\vec r}(-k)]Y⟩`, through `cut3_bil` for each triple. -/
theorem ret2_pair {ν : ℝ} (hν : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ)
    (g : ι → Bool → SlabWave → ℝ) {G Lg : ℝ} (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) G) (hLg : 0 ≤ Lg)
    (hL : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M) (K : Matrix J J ℝ) {j : ℕ} (i : Fin j)
    (Y : Ten J j) {E1 : ℝ}
    (hK : ‖legOp (K-∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
      cut3 ν (fun l b => rcw (g (r l) b)) T) i Y‖ ≤ E1) :
    |inner ℝ Y (legOp K i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
        (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν (fun l => g (r l)) T s (-k))) i Y)| ≤
      ‖Y‖*E1+∑ r : Fin 3 → ι,((1/2)*(T*rate3 ν G Lg T N)*
        (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y‖*‖Y‖)+
        T*(G*(1/ν^2))^3/(4*ν)*(‖cSum (perGen ν n M) (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)‖*‖Y‖+
          ‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y‖*‖cSum (perGen ν n M) Y‖)) := by
  set Φ : (Fin 3 → ι) → Matrix J J ℝ := fun r => posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
  have hsplit : inner ℝ Y (legOp K i Y)=inner ℝ Y (legOp (K-∑ r,Φ r*cut3 ν (fun l b => rcw (g (r l) b)) T) i Y)+
      ∑ r,inner ℝ (legOp (Φ r) i Y) (legOp (cut3 ν (fun l b => rcw (g (r l) b)) T) i Y) := by
    have e : ∀ r,inner ℝ Y (legOp (Φ r*cut3 ν (fun l b => rcw (g (r l) b)) T) i Y)=
        inner ℝ (legOp (Φ r) i Y) (legOp (cut3 ν (fun l b => rcw (g (r l) b)) T) i Y) := by
      intro r
      rw [← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp (Φ r)]
      simp only [Φ,posJ_tr]
    rw [legOp_sub,ContinuousLinearMap.sub_apply,inner_sub_right,legOp_sum,ContinuousLinearMap.sum_apply,
      inner_sum,Finset.sum_congr rfl fun r _ => e r]
    ring
  rw [hsplit,add_sub_assoc,← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)))
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  · exact cut3_bil hν (w r) hLg (fun l b x y => hL (r l) b x y) (fun l s k => hg (r l) s k) hT hn hM i _ _

end
end SlabHeat3D
