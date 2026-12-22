import SlabHeat3D.InnerBand

/-! # M3, Lemma le:inner-band: the norm of the result through `E`

Paper (Lemma le:inner-band): "so for `θ_*` small the product of the two
multipliers acts within the range of `E` on opposite polarizations, and the
result vanishes."

`E` restricts the two normal angles in the exact stiffness basis to
`[θ_*,π-θ_*]` on opposite polarizations. Its norm is read in the mode
coordinates `U^*ZU` of a family of real orthonormal layer bases `φ^k_j`, one
per transverse mode, with the transverse characters `χ_k`: these columns are
orthogonal of norm `M`, so `U U^*=M²` and `Σ|U^*ZU|²=M⁴Σ Z²` (Parseval). On
eigenvectors the two-leg multiplier multiplies each coefficient by
`ψ(μ_a)ψ(μ_b)`, which vanishes off the window; hence the result is bounded
by `sup|ψ|²` times the norm of `E` applied to the input.
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix
open scoped Real Topology ComplexConjugate Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section coord
variable {n M : ℕ} [NeZero M]

/-- The mode basis matrix `U_{s,(k,j)}=φ^k_j(s₁)χ_k(s₂)`. -/
def modeU (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) : Matrix (Site n M) (Face M × Fin (n+1)) ℂ :=
  fun s a => modeVec (φ a.1 a.2) a.1 s

/-- The mode coefficients `U^*ZU` of a site matrix. -/
def modeCoef (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    Matrix (Face M × Fin (n+1)) (Face M × Fin (n+1)) ℂ :=
  (modeU φ)ᴴ*complexStiffness Z*modeU φ

theorem modeCoef_apply (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z : Matrix (Site n M) (Site n M) ℝ)
    (a b : Face M × Fin (n+1)) :
    modeCoef φ Z a b=star (modeVec (φ a.1 a.2) a.1) ⬝ᵥ (complexStiffness Z *ᵥ modeVec (φ b.1 b.2) b.1) := by
  simp only [modeCoef,Matrix.mul_apply,conjTranspose_apply,modeU,dotProduct,mulVec,Pi.star_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

theorem char_complete (x y : Face M) :
    ∑ k : Face M,modeChar k x*star (modeChar k y)=if x=y then (M:ℂ)^2 else 0 := by
  have e (k : Face M) : modeChar k x*star (modeChar k y)=modeChar k (x-y) := by
    rw [sub_eq_add_neg,modeChar_add,Bonded.modeChar_neg_conj]; rfl
  simp only [e,modeChar_sum,sub_eq_zero]

theorem layer_complete {φ : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ j l,∑ i,φ j i*φ l i=if j=l then 1 else 0) (i i' : Fin (n+1)) :
    ∑ j,φ j i*φ j i'=if i=i' then 1 else 0 := by
  set Φ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of φ
  have h1 : Φ*Φᵀ=1 := by
    ext j l; simp only [Φ,Matrix.mul_apply,transpose_apply,of_apply,h,Matrix.one_apply]
  have h2 : Φᵀ*Φ=1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 i) i'
  simpa only [Φ,Matrix.mul_apply,transpose_apply,of_apply,Matrix.one_apply] using this

/-- **The mode basis is complete**: `UU^*=M²`. -/
theorem modeU_complete {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) :
    modeU φ*(modeU φ)ᴴ=((M:ℂ)^2) • (1 : Matrix (Site n M) (Site n M) ℂ) := by
  ext s s'
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have e (k : Face M) : ∑ j,modeU φ s (k,j)*(modeU φ)ᴴ (k,j) s'=
      ((∑ j,φ k j s.1*φ k j s'.1 : ℝ):ℂ)*(modeChar k s.2*star (modeChar k s'.2)) := by
    simp only [modeU,modeVec,conjTranspose_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
    push_cast; rw [Finset.sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun k _ => e k]
  simp only [layer_complete (h _)]
  obtain ⟨i,x⟩ := s; obtain ⟨i',x'⟩ := s'
  by_cases hi : i=i'
  · simp only [hi,if_true,Complex.ofReal_one,one_mul,char_complete,Matrix.smul_apply,Matrix.one_apply,
      Prod.mk.injEq,true_and,smul_eq_mul]
    split_ifs <;> simp
  · simp only [hi,if_false,Complex.ofReal_zero,zero_mul,sum_const_zero,Matrix.smul_apply,Matrix.one_apply,
      Prod.mk.injEq,false_and,smul_eq_mul,mul_zero]

/-- **Parseval in mode coordinates**: `Σ|U^*ZU|²=M⁴Σ Z²`. -/
theorem mode_parseval {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (Z : Matrix (Site n M) (Site n M) ℝ) :
    ∑ a,∑ b,‖modeCoef φ Z a b‖^2=(M:ℝ)^4*∑ s,∑ t,Z s t^2 := by
  set U := modeU φ
  set Zc := complexStiffness Z
  have hU := modeU_complete h
  have hC : modeCoef φ Z*(modeCoef φ Z)ᴴ=((M:ℂ)^2) • (Uᴴ*(Zc*(Zcᴴ*U))) := by
    simp only [modeCoef,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hU,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_smul]
  have ht : trace (Uᴴ*(Zc*(Zcᴴ*U)))=(M:ℂ)^2*trace (Zc*Zcᴴ) := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,hU,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,trace_smul,smul_eq_mul]
  have l : trace (modeCoef φ Z*(modeCoef φ Z)ᴴ)=∑ a,∑ b,((‖modeCoef φ Z a b‖^2 : ℝ):ℂ) := by
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have r : trace (Zc*Zcᴴ)=∑ s,∑ t,((Z s t^2 : ℝ):ℂ) := by
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Zc,complexStiffness,map_apply,
      Complex.ofRealHom_eq_coe,Complex.star_def,Complex.conj_ofReal]
    push_cast; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have := congrArg trace hC
  rw [trace_smul,ht,r,l,smul_eq_mul] at this
  have e : ((∑ a,∑ b,‖modeCoef φ Z a b‖^2 : ℝ):ℂ)=(((M:ℝ)^4*∑ s,∑ t,Z s t^2 : ℝ):ℂ) := by
    push_cast at this ⊢; rw [this]; ring
  exact_mod_cast e

end coord


/-! ### The two legs in mode coordinates, and the window -/

section window
variable {n M : ℕ} [NeZero M]

/-- A symmetric `C` with real eigenvalues on the basis vectors multiplies the
mode coefficient by both. -/
theorem modeCoef_two_leg (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (C Z : Matrix (Site n M) (Site n M) ℝ)
    (hC : Cᵀ=C) {a b : Face M × Fin (n+1)} {x y : ℝ}
    (ha : complexStiffness C *ᵥ modeVec (φ a.1 a.2) a.1=(x:ℂ) • modeVec (φ a.1 a.2) a.1)
    (hb : complexStiffness C *ᵥ modeVec (φ b.1 b.2) b.1=(y:ℂ) • modeVec (φ b.1 b.2) b.1) :
    modeCoef φ (C*Z*Cᵀ) a b=x*y*modeCoef φ Z a b := by
  rw [modeCoef_apply,modeCoef_apply]
  set v := modeVec (φ a.1 a.2) a.1
  set w := modeVec (φ b.1 b.2) b.1
  have ch : (complexStiffness C)ᴴ=complexStiffness C := by
    ext i j; simp only [conjTranspose_apply,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,
      Complex.star_def,Complex.conj_ofReal]; rw [← transpose_apply C j i,hC]
  have lv : star v ᵥ* complexStiffness C=(x:ℂ) • star v := by
    rw [← ch,← star_mulVec,ha,star_smul]; congr 1; exact Complex.conj_ofReal x
  rw [hC,cstiff_mul,cstiff_mul,← mulVec_mulVec,← mulVec_mulVec,hb,dotProduct_mulVec,lv,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- The window `[θ_*,π-θ_*]` on both legs. -/
def InWindow (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) (a b : Face M × Fin (n+1)) : Prop :=
  θ a.1 a.2 ∈ Icc θs (π-θs) ∧ θ b.1 b.2 ∈ Icc θs (π-θs)

/-- `M⁴‖EZ‖²` on one block: the mode coefficients with both angles in the
window. -/
def windowSq (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : ℝ := by
  classical
  exact ∑ a,∑ b,if InWindow θ θs a b then ‖modeCoef φ Z a b‖^2 else 0

/-- **The two-leg multiplier through `E`** on one block. -/
theorem band_block {ψ : ℝ → ℝ} (hψ : ∀ x,1 ≤ |x| → ψ x=0) {B : ℝ} (hB : ∀ x,|ψ x| ≤ B)
    {θs : ℝ} (hθπ : θs ≤ π/2) (hθs : 3/4 ≤ Real.cos θs) {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2)
    (hf2 : ε*Bonded.fSum ≤ 1/2) {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} {θ : Face M → Fin (n+1) → ℝ}
    (orth : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hθ : ∀ k j,θ k j ∈ Icc 0 π)
    (eig : ∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
      Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j)
    (Z : Matrix (Site n M) (Site n M) ℝ) :
    (M:ℝ)^4*hsN (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)*Z*
        (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))ᵀ)^2 ≤ B^4*windowSq φ θ θs Z := by
  classical
  set Ψ := cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)
  set m : Face M × Fin (n+1) → ℝ := fun a => ψ (Bonded.hMode M ε a.1 (-2*Real.cos (θ a.1 a.2))-modeA a.1)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have ev (a : Face M × Fin (n+1)) : complexStiffness Ψ *ᵥ modeVec (φ a.1 a.2) a.1=
      (m a:ℂ) • modeVec (φ a.1 a.2) a.1 := exact_mode_eigen he ψ (eig a.1 a.2)
  have off (a : Face M × Fin (n+1)) (h : ¬ θ a.1 a.2 ∈ Icc θs (π-θs)) : m a=0 := by
    have hw : θ a.1 a.2<θs ∨ π-θs<θ a.1 a.2 := by
      simpa only [Set.mem_Icc,not_and_or,not_le] using h
    exact window_zero hψ hθπ hθs he hsm hf2 a.1 (hθ a.1 a.2).1 (hθ a.1 a.2).2 hw
  rw [hsN_sq,← mode_parseval orth,windowSq,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [modeCoef_two_leg φ Ψ Z (cfc_symm ψ) (ev a) (ev b),norm_mul,norm_mul]
  have na : ‖(m a:ℂ)‖ ≤ B := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hB _
  have nb : ‖(m b:ℂ)‖ ≤ B := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hB _
  split_ifs with hw
  · have q : ‖(m a:ℂ)‖*‖(m b:ℂ)‖ ≤ B^2 := by
      rw [sq]; exact mul_le_mul na nb (norm_nonneg _) B0
    have q2 : (‖(m a:ℂ)‖*‖(m b:ℂ)‖)^2 ≤ (B^2)^2 := pow_le_pow_left₀ (by positivity) q 2
    calc (‖(m a:ℂ)‖*‖(m b:ℂ)‖*‖modeCoef φ Z a b‖)^2=(‖(m a:ℂ)‖*‖(m b:ℂ)‖)^2*‖modeCoef φ Z a b‖^2 := by ring
      _ ≤ (B^2)^2*‖modeCoef φ Z a b‖^2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg _)
      _ = B^4*‖modeCoef φ Z a b‖^2 := by ring
  · have z : m a=0 ∨ m b=0 := by
      by_contra c
      obtain ⟨c1,c2⟩ := not_or.mp c
      exact hw ⟨by_contra fun h => c1 (off a h),by_contra fun h => c2 (off b h)⟩
    rcases z with z | z <;> simp [z]

end window


/-! ### Opposite polarizations, and the lemma -/

section bandlemma
variable {n M : ℕ} [NeZero M]

theorem hsN_blocks_sq {ι : Type} [Fintype ι] (A B C D : Matrix ι ι ℝ) :
    hsN (fromBlocks A B C D)^2=hsN A^2+hsN B^2+hsN C^2+hsN D^2 := by
  simp only [hsN_sq,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,sum_add_distrib]
  ring

/-- `‖EY‖²`: the window part of the opposite polarizations of `Y`, read in
the mode coordinates and normalized by Parseval. -/
def eNormSq (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : ℝ :=
  ((M:ℝ)^4)⁻¹*(windowSq φ θ θs (oppPart Y).toBlocks₁₁+windowSq φ θ θs (oppPart Y).toBlocks₁₂+
    windowSq φ θ θs (oppPart Y).toBlocks₂₁+windowSq φ θ θs (oppPart Y).toBlocks₂₂)

/-- **The result is controlled by `E`**: `‖ψ(H-a_⊥)^{⊗2}Y°‖²≤sup|ψ|⁴‖EY‖²`. -/
theorem band_E {ψ : ℝ → ℝ} (hψ : ∀ x,1 ≤ |x| → ψ x=0) {B : ℝ} (hB : ∀ x,|ψ x| ≤ B)
    {θs : ℝ} (hθπ : θs ≤ π/2) (hθs : 3/4 ≤ Real.cos θs) {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2)
    (hf2 : ε*Bonded.fSum ≤ 1/2) {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} {θ : Face M → Fin (n+1) → ℝ}
    (orth : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hθ : ∀ k j,θ k j ∈ Icc 0 π)
    (eig : ∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
      Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    hsN (liftJ (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))*oppPart Y*
        (liftJ (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)))ᵀ)^2 ≤ B^4*eNormSq φ θ θs Y := by
  have M4 : 0<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  have h (Z : Matrix (Site n M) (Site n M) ℝ) :
      hsN (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)*Z*(cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))ᵀ)^2 ≤
        ((M:ℝ)^4)⁻¹*(B^4*windowSq φ θ θs Z) := by
    rw [le_inv_mul_iff₀ M4]; exact band_block hψ hB hθπ hθs he hsm hf2 orth hθ eig Z
  rw [lift_conj_blocks,hsN_blocks_sq]
  have := h (oppPart Y).toBlocks₁₁; have := h (oppPart Y).toBlocks₁₂
  have := h (oppPart Y).toBlocks₂₁; have := h (oppPart Y).toBlocks₂₂
  calc _ ≤ ((M:ℝ)^4)⁻¹*(B^4*windowSq φ θ θs (oppPart Y).toBlocks₁₁)+
        ((M:ℝ)^4)⁻¹*(B^4*windowSq φ θ θs (oppPart Y).toBlocks₁₂)+
        ((M:ℝ)^4)⁻¹*(B^4*windowSq φ θ θs (oppPart Y).toBlocks₂₁)+
        ((M:ℝ)^4)⁻¹*(B^4*windowSq φ θ θs (oppPart Y).toBlocks₂₂) := by linarith
    _ = B^4*eNormSq φ θ θs Y := by unfold eNormSq; ring

/-- **Lemma le:inner-band.** Let `Y` be quadratic coefficients in Hartree
energy coordinates as in Lemma le:fibre (`‖Y‖≤b`, vanishing two-leg loss),
and let `‖EY‖` be small for the window `[θ_*,π-θ_*]` of a family of
orthonormal eigenbases of the exact stiffness. Then for continuous `ψ`
supported in `(-1,1)`,
`Σ_p‖ψ(-2cos k₁)ψ(-2cos(p-k)₁)f_p(k)‖²` is small. -/
theorem inner_band {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : ∀ x,1 ≤ |x| → ψ x=0) {θs : ℝ} (hθπ : θs ≤ π/2)
    (hθs : 3/4 ≤ Real.cos θs) {b : ℝ} (hb : 0<b) {δ : ℝ} (hδ : 0<δ) :
    ∃ τ>0,∃ e>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<(1:ℝ)^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
      (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ),
      (∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) → (∀ k j,θ k j ∈ Icc 0 π) →
      (∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
        Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j) →
      n₀ ≤ n → ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n M one_pos zero_le_one a s) Y) ≤ τ →
      eNormSq φ θ θs Y ≤ τ →
      4*(slabVolume n M)⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
          (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*
            fib Y p k)‖^2 ≤ δ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hψc.continuousOn
  set B := max C 0+1
  have B0 : 0<B := by positivity
  have hB : ∀ x,|ψ x| ≤ B := fun x => by
    by_cases hx : 1 ≤ |x|
    · rw [hψ x hx,abs_zero]; exact B0.le
    · have : x ∈ Icc (-1:ℝ) 1 := by
        push Not at hx; exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
      have := hC x this; rw [Real.norm_eq_abs] at this
      linarith [le_max_left C 0]
  set d := Real.sqrt (δ/8)
  have d0 : 0<d := Real.sqrt_pos.2 (by positivity)
  have dd : 2*(2*d)^2=δ := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  obtain ⟨τ₁,τ10,e₁,e10,n₀,hr⟩ := inner_band_replace (ν:=1) one_pos hb hψc d0
  set τ₂ := (d/B^2)^2
  have τ20 : 0<τ₂ := by positivity
  set w := |n3W 1 1|+|Bonded.fSum|+1
  have w0 : 0<w := by positivity
  refine ⟨min τ₁ τ₂,lt_min τ10 τ20,min e₁ (1/(2*w)),lt_min e10 (by positivity),n₀,
    fun n M _ ε a s Y φ θ orth hθ eig hn he hY hL hE => ?_⟩
  have he1 : ε ≤ 1/(2*w) := he.trans (min_le_right _ _)
  have q : ε*w ≤ 1/2 := by rw [le_div_iff₀ (by positivity)] at he1; nlinarith
  have hsm : ε*n3W 1 1 ≤ 1/2 := by nlinarith [le_abs_self (n3W 1 1),abs_nonneg Bonded.fSum]
  have hf2 : ε*Bonded.fSum ≤ 1/2 := by nlinarith [le_abs_self Bonded.fSum,abs_nonneg (n3W 1 1)]
  have r := hr n M a s Y hn (he.trans (min_le_left _ _)) hY (hL.trans (min_le_left _ _))
  have bE := band_E hψ hB hθπ hθs a hsm hf2 orth hθ eig Y
  have hE2 : eNormSq φ θ θs Y ≤ τ₂ := hE.trans (min_le_right _ _)
  set X := hsN (liftJ (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))*oppPart Y*
    (liftJ (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)))ᵀ)
  have X0 : 0 ≤ X := hsN_nonneg _
  have Xd : X ≤ d := by
    have : X^2 ≤ d^2 := by
      calc X^2 ≤ B^4*eNormSq φ θ θs Y := bE
        _ ≤ B^4*τ₂ := mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = d^2 := by simp only [τ₂]; field_simp
    nlinarith
  calc _ ≤ 2*(X+d)^2 := r
    _ ≤ 2*(2*d)^2 := by gcongr; linarith
    _ = δ := dd

end bandlemma

end
end SlabHeat3D.EulerSum
