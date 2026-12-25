import SlabHeat3D.M4GrLoc2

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
open scoped ComplexConjugate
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

end
end SlabHeat3D
