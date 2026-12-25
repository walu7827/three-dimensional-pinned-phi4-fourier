import SlabHeat3D.M4GrLoc2
import SlabHeat3D.M4DirLevelAbs
import SlabHeat3D.M4RetNewest

/-!
# M4, le:gr-shift second bound, leg by leg

`grPper_DT` bounds `‖𝒫^{per}_jZ-(D_T)_{[j]}Z‖` by `j(B_T+T^{-2})H‖𝖩_jZ‖+jT^{-2}‖Z‖`. In pr:dir-energy the
second part is read against the weight `S^{⊗j}`; a norm bound would cost `‖S^{⊗j}Z‖\le(3/2)^j‖Z‖`. The
paper's reading is leg by leg: on the eigenbasis the multiplier of `𝒫^{per}-(D_T)_{[j]}` is
`(e^{iΛ_αH}-1)G_α+\sum_i(g-d)(α_i)`, and the second part is the one-leg sum `𝖷_{[j]}` of the real
matrix `X` with symbol `g-d`, `|g-d|\le T^{-2}`. Here: the real matrix of a conjugation-symmetric symbol
(`eigMat`), its left eigenvalues and vector norm, and the conjugation symmetry of `g` (`gsym_flip`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem slab_char_negk (k : SlabGrid n M) (x : Site n M) : slabChar (-k) x=conj (slabChar k x) := by
  rw [slab_char_conj]
  simp [slabChar,faceCharacter,neg_mul,mul_neg]

theorem zPhase_flip (z : ℤ × ℤ) (β : SlabGrid n M × Bool) : zPhase z (flipB β)=conj (zPhase z β) := by
  simp only [zPhase,flipB,Equiv.coe_fn_mk,slab_char_negk]

/-- **The symbol of the expanded (gr-P) is conjugation-symmetric.** -/
theorem gsym_flip (ν : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (β : SlabGrid n M × Bool) :
    gsym ν a τ z (flipB β)=conj (gsym ν a τ z β) := by
  simp only [gsym,map_sum,map_mul,Complex.conj_ofReal,zPhase_flip,lam_flipB,← Complex.exp_conj,
    Complex.conj_I]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

/-- The real matrix with symbol `σ` on the eigenbasis. -/
def eigMat (σ : SlabGrid n M × Bool → ℂ) : Matrix J J ℝ := fun x y => (∑ β,σ β*pe β x*conj (pe β y)).re

theorem eigMat_real {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) (x y : J) :
    ((eigMat σ x y:ℝ):ℂ)=∑ β,σ β*pe β x*conj (pe β y) := by
  have : conj (∑ β,σ β*pe β x*conj (pe β y))=∑ β,σ β*pe β x*conj (pe β y) := by
    rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
    refine sum_congr rfl fun β _ => ?_
    rw [hσ,← pe_conj,← pe_conj,Complex.conj_conj]
    simp only [map_mul,Complex.conj_conj]
  exact Complex.conj_eq_iff_re.mp this

theorem eigMat_left {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) :
    LeftEig pe (eigMat σ) σ := by
  intro β s
  simp only [eigMat_real hσ,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(σ β'*pe β' x*conj (pe β' s))=
      σ β'*conj (pe β' s)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

/-- The coefficients of `Av` for a matrix with left eigenvalues `μ`. -/
theorem coef_left {A : Matrix J J ℝ} {μ : SlabGrid n M × Bool → ℂ} (hA : LeftEig pe A μ) (v : J → ℝ)
    (β : SlabGrid n M × Bool) :
    coef pe (fun x => ((A *ᵥ v) x:ℂ)) β=μ β*coef pe (fun x => (v x:ℂ)) β := by
  simp only [coef,mulVec,dotProduct]
  push_cast
  simp only [mul_sum]
  rw [sum_comm]
  have : ∀ s,∑ x,conj (pe β x)*((A x s:ℂ)*(v s:ℂ))=(∑ x,conj (pe β x)*(A x s:ℂ))*(v s:ℂ) := by
    intro s; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
  simp only [this,hA β]
  exact sum_congr rfl fun s _ => by ring

/-- **The vector norm of a matrix with bounded left eigenvalues.** -/
theorem left_vec_norm {A : Matrix J J ℝ} {μ : SlabGrid n M × Bool → ℂ} (hA : LeftEig pe A μ) {ε : ℝ}
    (hμ : ∀ β,‖μ β‖ ≤ ε) (v : J → ℝ) :
    ∑ x,(A *ᵥ v) x^2 ≤ ε^2*∑ x,v x^2 := by
  have p1 := parseval pe_orth pe_compl (fun x => ((A *ᵥ v) x:ℂ))
  have p2 := parseval pe_orth pe_compl (fun x => (v x:ℂ))
  simp only [Complex.normSq_ofReal] at p1 p2
  have e1 : ∑ x,(A *ᵥ v) x^2=∑ x,(A *ᵥ v) x*(A *ᵥ v) x := sum_congr rfl fun _ _ => sq _
  have e2 : ∑ x,v x^2=∑ x,v x*v x := sum_congr rfl fun _ _ => sq _
  rw [e1,e2,p1,p2,mul_sum]
  refine sum_le_sum fun β _ => ?_
  rw [coef_left hA,Complex.normSq_mul,Complex.normSq_eq_norm_sq]
  have h := hμ β
  have : ‖μ β‖^2 ≤ ε^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact mul_le_mul_of_nonneg_right this (Complex.normSq_nonneg _)

/-- The symbol difference `g-d^T`. -/
def gdsym (ν T : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (β : SlabGrid n M × Bool) : ℂ :=
  gsym ν a τ z β-dsym ν T β

theorem gdsym_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (β : SlabGrid n M × Bool) : gdsym (n:=n) (M:=M) ν T a τ z (flipB β)=conj (gdsym ν T a τ z β) := by
  simp only [gdsym,gsym_flip,dsym_flip hν,map_sub]

theorem tcoef_eigMat {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) {j : ℕ} (Z : Ten J j)
    (α : Fin j → SlabGrid n M × Bool) :
    tcoef pe (cSum (eigMat σ) Z) α=(∑ i,σ (α i))*tcoef pe Z α := by
  rw [cSum,ContinuousLinearMap.sum_apply,tcoef_sum]
  simp only [tcoef_left (eigMat_left hσ),sum_mul]

/-- **le:gr-shift second bound, leg by leg**: the symbol error of the expansion is the one-leg sum
`𝖷_{[j]}Z` with `X=\mathrm{eigMat}(g-d^T)`, and the rest is the propagation `(e^{iΛH}-1)`:
`‖𝒫^{per}_jZ-(D_T)_{[j]}Z-𝖷_{[j]}Z‖\le j(B_T+T^{-2})H‖𝖩_jZ‖`. -/
theorem grPper_DT_leg {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    {Bd : ℝ} (hBd : ∀ k s,‖dT ν T k s‖ ≤ Bd)
    {H : ℝ} (hH : 0 ≤ H) {j : ℕ} (Z : Ten J j) :
    ‖grPper (n:=n) (M:=M) ν H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-cSum (eigMat (gdsym ν T a τ z)) Z‖ ≤
      j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖ := by
  set ε := T^(-2:ℝ)
  have hε : 0 ≤ ε := by positivity
  have hB : 0 ≤ Bd := (norm_nonneg _).trans (hBd (0,0,0) true)
  set c := fun α : Fin j → SlabGrid n M × Bool => tcoef pe Z α
  set G := fun α : Fin j → SlabGrid n M × Bool => ∑ i,gsym ν a τ z (α i)
  set X := grPper (n:=n) (M:=M) ν H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-cSum (eigMat (gdsym ν T a τ z)) Z
  have hσ := gdsym_flip (n:=n) (M:=M) hν T a τ z
  have cX : ∀ α,tcoef pe X α=((Complex.exp (Complex.I*tLam ν α*H)-1)*G α)*c α := by
    intro α
    rw [tcoef_sub,tcoef_sub,tcoef_grPper hν,tcoef_DT hν,tcoef_eigMat hσ]
    simp only [gdsym,sum_sub_distrib,G,c]; ring
  have gd := fun β => gsym_approx (n:=n) (M:=M) T a τ z happ hρ1 hρ2 β
  have hG : ∀ α,‖G α‖ ≤ j*(Bd+ε) := by
    intro α
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i,‖gsym ν a τ z (α i)‖ ≤ Bd+ε := fun i => by
      have h1 := hBd (gwv (α i).1) (α i).2
      have h2 := norm_sub_norm_le (gsym ν a τ z (α i)) (dsym (n:=n) (M:=M) ν T (α i))
      have h3 := gd (α i)
      unfold dsym at h2 h3; linarith
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : ∀ α,‖(Complex.exp (Complex.I*tLam ν α*H)-1)*G α‖ ≤ j*(Bd+ε)*H*abs (tLam ν α) := by
    intro α
    have e : Complex.exp (Complex.I*tLam ν α*H)-1=Complex.exp (Complex.I*((tLam ν α*H:ℝ):ℂ))-1 := by
      push_cast; ring_nf
    rw [e,norm_mul]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=tLam (n:=n) (M:=M) ν α*H)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hH] at h1
    have := mul_le_mul h1 (hG α) (norm_nonneg _) (by positivity)
    nlinarith [abs_nonneg (tLam (n:=n) (M:=M) ν α)]
  have pX := tparseval pe_orth pe_compl X
  have pJ := tparseval pe_orth pe_compl (cSum (perGen ν n M) Z)
  simp only [cX,tcoef_J hν,norm_mul] at pX pJ
  simp only [Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at pJ
  have key := sum_sq_bound (fun α => abs (tLam (n:=n) (M:=M) ν α)*‖c α‖) (fun α => ‖c α‖)
    (fun α => ‖(Complex.exp (Complex.I*tLam ν α*H)-1)*G α‖*‖c α‖)
    (A:=j*(Bd+ε)*H) (b:=0) (by positivity) le_rfl (fun α => by positivity)
    (fun α => norm_nonneg _) (fun α => by positivity) (fun α => by
      have := mul_le_mul_of_nonneg_right (hm α) (norm_nonneg (c α))
      nlinarith [norm_nonneg (c α)])
  have s1 : Real.sqrt (∑ α,(abs (tLam (n:=n) (M:=M) ν α)*‖c α‖)^2)=‖cSum (perGen ν n M) Z‖ := by
    rw [show (∑ α,(abs (tLam (n:=n) (M:=M) ν α)*‖c α‖)^2)=‖cSum (perGen ν n M) Z‖^2 by
      rw [pJ]]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [s1,zero_mul,add_zero] at key
  have : ‖X‖^2 ≤ (j*(Bd+ε)*H*‖cSum (perGen ν n M) Z‖)^2 := by
    rw [pX]; refine le_trans (le_of_eq (sum_congr rfl fun α _ => ?_)) key
    dsimp only
    rw [norm_mul]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this

/-- **The one-leg symbol error is small**: `|(eigMat(g-d^T)v)|\le T^{-2}|v|`. -/
theorem gd_vec_norm {ν : ℝ} (hν : 0<ν) (T : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) (v : J → ℝ) :
    ∑ x,(eigMat (gdsym (n:=n) (M:=M) ν T a τ z) *ᵥ v) x^2 ≤ (T^(-2:ℝ))^2*∑ x,v x^2 :=
  left_vec_norm (eigMat_left (gdsym_flip hν T a τ z))
    (fun β => by rw [gdsym]; exact gsym_approx T a τ z happ hρ1 hρ2 β) v

/-- **The weighted reading of a one-leg operator** (pr:dir-energy, first line): for `0\le S\le c` and
`|Xv|\le ε|v|`, `|⟨S^{⊗j}Z,X_hZ⟩|\le\sqrt c\,ε\sqrt{W_h(1)}\sqrt{N^S}`. -/
theorem pair_leg_cs {j : ℕ} {S X : Matrix J J ℝ} (hS : S.PosSemidef) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hSc : (c • (1 : Matrix J J ℝ)-S).PosSemidef) (hX : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ ε^2*∑ x,v x^2)
    (h : Fin j) (Z : Ten J j) :
    |inner ℝ (prodOp (fun _ => S) Z) (legOp X h Z)| ≤
      Real.sqrt c*ε*Real.sqrt (wLeg S h 1 Z)*Real.sqrt (inner ℝ (prodOp (fun _ => S) Z) Z) := by
  obtain ⟨Y,hY⟩ := prod_factor (T:=fun _ => S) (fun _ => hS) h Z
  obtain ⟨F,hF⟩ := psd_factor hS
  have e0 : Function.update (fun _ => S) h S=fun _ => S := by funext l; by_cases hl : l=h <;> simp [hl]
  have hN : inner ℝ (prodOp (fun _ => S) Z) Z=inner ℝ Y (legOp S h Y) := by rw [← hY S,e0]
  have hW : wLeg S h 1 Z=‖Y‖^2 := by
    unfold wLeg; rw [legOp_one,ContinuousLinearMap.one_apply,hY 1,legOp_one,ContinuousLinearMap.one_apply,
      real_inner_self_eq_norm_sq]
  -- the pairing as a one-leg reading
  have e1 : inner ℝ (prodOp (fun _ => S) Z) (legOp X h Z)=inner ℝ (prodOp (Function.update (fun _ => S) h (Xᵀ*S)) Z) Z := by
    rw [real_inner_comm,inner_legOp,real_inner_comm]
    congr 1
    have : (legOp Xᵀ h).comp (prodOp (fun _ => S))=prodOp (Function.update (fun _ => S) h (Xᵀ*S)) := by
      rw [legOp_eq_prodOp,prodOp_comp]
      congr 1; funext l
      by_cases hl : l=h
      · subst hl; simp
      · simp [hl]
    rw [← this]; rfl
  rw [e1,hY]
  -- `⟨Y,(X^TF^TF)_hY⟩=⟨(FX)_hY,F_hY⟩`
  have e2 : inner ℝ Y (legOp (Xᵀ*S) h Y)=inner ℝ (legOp (F*X) h Y) (legOp F h Y) := by
    have : Xᵀ*S=(F*X)ᵀ*F := by rw [hF,transpose_mul,Matrix.mul_assoc]
    rw [this,← legOp_mul,ContinuousLinearMap.comp_apply,inner_legOp (F*X)]
  have e3 : inner ℝ Y (legOp S h Y)=‖legOp F h Y‖^2 := by
    rw [hF,← legOp_mul,ContinuousLinearMap.comp_apply,← inner_legOp F,real_inner_self_eq_norm_sq]
  -- the vector bound of `FX`
  have hFX : ∀ v : J → ℝ,∑ a,(∑ b,(F*X) a b*v b)^2 ≤ (Real.sqrt c*ε)^2*∑ a,v a^2 := by
    intro v
    have hw : ∀ a,(∑ b,(F*X) a b*v b)=(F *ᵥ (X *ᵥ v)) a := fun a => by
      rw [mulVec_mulVec]; rfl
    simp only [hw]
    set w := X *ᵥ v
    have k1 : ∑ a,(F *ᵥ w) a^2=bil S w w := by
      rw [bil_eq_dot,hF,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
      simp only [dotProduct,sq]
    have k2 : bil S w w ≤ c*∑ a,w a^2 := by
      have := hSc.dotProduct_mulVec_nonneg w
      rw [star_trivial,← bil_eq_dot,bil_sub,bil_smul,bil_one_eq] at this
      linarith
    have k3 := hX v
    rw [mul_pow,Real.sq_sqrt hc,k1]
    have := mul_le_mul_of_nonneg_left k3 hc
    linarith
  have hn := norm_legOp_le (F*X) h (by positivity) hFX Y
  rw [e2]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hW,Real.sqrt_sq (norm_nonneg _),hN,e3,Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)


/-- **The first line read leg by leg**: with `‖𝒫Z-D_{[j]}Z-𝖷_{[j]}Z‖\le ρ`, `|Xv|\le ε|v|`,
`\frac12\le S_s\le\frac32`, the reading `|⟨S_sZ,D_{[j]}Z⟩+L|\le A_1` (`ret_weight_ten`) and
`‖S_nZ-S_sZ‖\le A_3`, `|⟨S_nZ,𝒫Z⟩+L|\le A_1+\sqrt3εjN^{S_s}+‖S_sZ‖ρ+A_3‖𝒫Z‖`. -/
theorem first_line_leg {j : ℕ} {Ss : Matrix J J ℝ} (hS : Ss.PosSemidef)
    (hlo : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef)
    {X D : Matrix J J ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ ε^2*∑ x,v x^2)
    (Z PZ SnZ : Ten J j) {ρ L A1 A3 : ℝ}
    (hP : ‖PZ-cSum D Z-cSum X Z‖ ≤ ρ) (h1 : |inner ℝ (prodOp (fun _ => Ss) Z) (cSum D Z)+L| ≤ A1)
    (h3 : ‖SnZ-prodOp (fun _ => Ss) Z‖ ≤ A3) :
    |inner ℝ SnZ PZ+L| ≤
      A1+Real.sqrt 3*ε*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+‖prodOp (fun _ => Ss) Z‖*ρ+A3*‖PZ‖ := by
  set SZ := prodOp (fun _ => Ss) Z
  set Ns := inner ℝ SZ Z
  have hNs : 0 ≤ Ns := by
    have := N_lower_pow hS (by norm_num) hlo Z
    have : 0 ≤ (1/2:ℝ)^j*‖Z‖^2 := by positivity
    linarith
  -- each leg
  have hz : (Ss-(0:ℝ) • (1 : Matrix J J ℝ)).PosSemidef := by rw [zero_smul,sub_zero]; exact hS
  have leg : ∀ h,|inner ℝ SZ (legOp X h Z)| ≤ Real.sqrt 3*ε*Ns := by
    intro h
    have c := pair_leg_cs hS (by norm_num) hε hup hX h Z
    have w := (wLeg_one_N (by norm_num) hS hup hlo h Z).1
    have hw0 : 0 ≤ wLeg Ss h 1 Z := by
      have := (wLeg_one_N (le_refl 0) hS hup hz h Z).2
      nlinarith
    have hw : Real.sqrt (wLeg Ss h 1 Z) ≤ Real.sqrt 2*Real.sqrt Ns := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have e : Real.sqrt (3/2)*Real.sqrt 2=Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsN : Real.sqrt Ns*Real.sqrt Ns=Ns := Real.mul_self_sqrt hNs
    calc _ ≤ Real.sqrt (3/2)*ε*Real.sqrt (wLeg Ss h 1 Z)*Real.sqrt Ns := c
      _ ≤ Real.sqrt (3/2)*ε*(Real.sqrt 2*Real.sqrt Ns)*Real.sqrt Ns := by gcongr
      _ = (Real.sqrt (3/2)*Real.sqrt 2)*ε*(Real.sqrt Ns*Real.sqrt Ns) := by ring
      _ = _ := by rw [e,hsN]
  have hsum : |inner ℝ SZ (cSum X Z)| ≤ j*(Real.sqrt 3*ε*Ns) := by
    rw [cSum,ContinuousLinearMap.sum_apply,inner_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => leg h).trans (le_of_eq ?_))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e : inner ℝ SnZ PZ+L=(inner ℝ SZ (cSum D Z)+L)+inner ℝ SZ (cSum X Z)+
      inner ℝ SZ (PZ-cSum D Z-cSum X Z)+inner ℝ (SnZ-SZ) PZ := by
    rw [inner_sub_right,inner_sub_right,inner_sub_left]; ring
  rw [e]
  have k2 := (abs_real_inner_le_norm SZ (PZ-cSum D Z-cSum X Z)).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  have k3 := (abs_real_inner_le_norm (SnZ-SZ) PZ).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  nlinarith

/-- **le:gr-shift, second bound, leg by leg**: the same comparison as `gr_shift_second`, with the
symbol error `g-d^T` kept as the one-leg operator `𝖷=eigMat(g-d^T)` (`|𝖷v|\le T^{-2}|v|`,
`gd_vec_norm`) instead of the bound `jT^{-2}‖Z‖`. -/
theorem gr_shift_leg {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {T : ℝ},0 ≤ T → ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τ i| ≤ H) →
      ∀ (R j : ℕ) (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ m) →
      ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-
          cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z‖ ≤
        j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*‖Z‖+2*(2*R+2)*m))+
          j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖ := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,hc⟩ := grP_per_compare hν
  refine ⟨κ,τ₀,Q,hκ,hτ₀,hQ,?_⟩
  intro n M _ ε hε hs T hT ι _ a τ z happ hρ1 hρ2 Bd hBd H hH hτ R j Z m hm
  have h1 := hc n M hε hs a τ z hH hτ R j Z hm
  have h2 := grPper_DT_leg hν hT a τ z happ hρ1 hρ2 hBd hH Z
  have e : grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-
      cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z=
      (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-grPper (n:=n) (M:=M) ν H a τ z j Z)+
      (grPper (n:=n) (M:=M) ν H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-
        cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **`hF` of `dir_level_combine`, leg by leg.** With the reading `ret_weight_ten`
(`|⟨S_sZ,D_{[j]}Z⟩+L|\le k_0jN^{S_s}+F`), the insertion comparison `gr_shift_leg`
(`‖𝒫Z-D_{[j]}Z-𝖷_{[j]}Z‖\le ρ`, `|𝖷v|\le ε|v|`) and `‖S_n-S_s‖\le e`:
`|⟨S_n^{⊗j}Z,𝒫Z⟩+L|\le(k_0+\sqrt3ε)jN^{S_s}+F+(7/4)^j‖Z‖ρ+je(7/4)^{j-1}‖Z‖‖𝒫Z‖`.
Only the last two terms carry `(7/4)^j`; they are paid by `n` (`ρ`, `e=κ/n`). -/
theorem hF_leg {j : ℕ} {Ss Sn : Matrix J J ℝ} (hS : Ss.PosSemidef)
    (hlo : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef)
    (hSs : ‖Ss‖ ≤ 7/4) (hSn : ‖Sn‖ ≤ 7/4) {e : ℝ} (hd : ‖Sn-Ss‖ ≤ e)
    {X D : Matrix J J ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ ε^2*∑ x,v x^2)
    (Z PZ : Ten J j) {ρ L k0 F : ℝ}
    (h1 : |inner ℝ (prodOp (fun _ => Ss) Z) (cSum D Z)+L| ≤ k0*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+F)
    (hP : ‖PZ-cSum D Z-cSum X Z‖ ≤ ρ) :
    |inner ℝ (prodOp (fun _ => Sn) Z) PZ+L| ≤
      (k0+Real.sqrt 3*ε)*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+F+(7/4:ℝ)^j*‖Z‖*ρ+
        j*e*(7/4:ℝ)^(j-1)*‖Z‖*‖PZ‖ := by
  have h3 : ‖prodOp (fun _ => Sn) Z-prodOp (fun _ => Ss) Z‖ ≤ j*e*(7/4:ℝ)^(j-1)*‖Z‖ := by
    refine (prodOp_sub_norm _ _ (by norm_num) (fun _ => hSn) (fun _ => hSs) Z).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : (j:ℝ)*‖Sn-Ss‖ ≤ j*e := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg j)
    have h0 : (0:ℝ) ≤ (7/4:ℝ)^(j-1)*‖Z‖ := by positivity
    nlinarith
  have hSZ : ‖prodOp (fun _ => Ss) Z‖ ≤ (7/4:ℝ)^j*‖Z‖ := by
    have := prodOp_norm_le (fun _ => Ss) (c:=fun _ => (7/4:ℝ)) (fun _ => by norm_num) (fun _ => hSs) Z
    rwa [prod_const,card_univ,Fintype.card_fin] at this
  have key := first_line_leg hS hlo hup hε hX Z PZ (prodOp (fun _ => Sn) Z) hP h1 h3
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hP
  have k2 := mul_le_mul_of_nonneg_right hSZ hρ
  nlinarith

end
end SlabHeat3D
