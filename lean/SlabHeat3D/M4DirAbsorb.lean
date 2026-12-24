import SlabHeat3D.M4DirWaveKernel
import SlabHeat3D.M4DirBoundary

/-!
# M4: the face band of le:dir-transport, paid by le:dir-boundary and eq:dir-S

directional.tex, le:dir-transport: "Terms confined to a fixed face band … are bounded above by
`nC‖E_{d_0}(m_1,p)‖²` and paid by Lemma le:dir-boundary and (eq:dir-S), leaving the term `-nΓ` on
each leg." With `S=I+τ(A_b-H_b+δ_b(B_1^{h_b})^*B_1^{h_b})`: "Since
`D_B((B_1^{h_b})^*B_1^{h_b})=-2(B_1^{h_b})^*ΓB_1^{h_b}`, the high face derivatives are absorbed,
and `-H_b` cancels the total derivative exactly", and `τC_b≤\frac12` pays the low ones with half of
the friction `D_BI=-2Γ`.

`slab_boundary` is le:dir-boundary (`dir_boundary`) on the slab, in matrix form, with the face
readings `faceMom`. `band_absorb` is the absorption, as a one-leg matrix inequality.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem faceMom_eq (U : Matrix I I ℝ) (y : J → ℝ) (l : ℕ) :
    faceMom U y l=‖(WithLp.toLp 2 (faceGamma *ᵥ ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y)) : EuclideanSpace ℝ J)‖ := by
  unfold faceMom
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [faceGamma_diag,mulVec_diagonal,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add,momL]

/-- **le:dir-boundary on the slab** (second inequality), in matrix form: for every `q` and `δ>0`
there are `C_b≥0` and a symmetric `H_b` with
`∑_{l≤q}‖ΓB^ly‖²≤C_b‖Γy‖²+δ‖ΓB^{q+1}y‖²+⟨y,(B^TH_b+H_bB)y⟩`, `B=B_1`. -/
theorem slab_boundary (hn : 0<n) (U : Matrix I I ℝ) (q : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,∃ H : Matrix J J ℝ,0 ≤ C ∧ Hᵀ=H ∧ ∀ y : J → ℝ,
      ∑ l ∈ range (q+1),faceMom U y l^2 ≤ C*faceMom U y 0^2+δ*faceMom U y (q+1)^2+
        bil (((energyDriftMatrix U)ᵀ)ᵀ*H+H*(energyDriftMatrix U)ᵀ) y y := by
  set B := (energyDriftMatrix U)ᵀ
  set T := Matrix.toEuclideanCLM (n:=J) (𝕜:=ℝ)
  have hstar : ∀ A : Matrix J J ℝ,star (T A)=T Aᵀ := fun A => by
    have e := T.map_star' A
    change T (star A)=star (T A) at e
    rw [← e,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have hG : ContinuousLinearMap.adjoint (T faceGamma)=T faceGamma := by
    rw [← ContinuousLinearMap.star_eq_adjoint,hstar,faceGamma_symm]
  have hGG : T faceGamma*T faceGamma=T faceGamma := by rw [← map_mul,faceGamma_idem hn]
  obtain ⟨C,Hc,hC,h⟩ := FiniteMin.dir_boundary (T faceGamma) (T B) hG hGG q δ hδ
  set Hm := T.symm Hc
  refine ⟨C,(1/2:ℝ) • (Hm+Hmᵀ),hC,by rw [transpose_smul,transpose_add,transpose_transpose,add_comm],fun y => ?_⟩
  have hp : ∀ l,FiniteMin.faceP (T faceGamma) (T B) l (WithLp.toLp 2 y)=
      WithLp.toLp 2 (faceGamma *ᵥ ((B^l) *ᵥ y)) := fun l => by
    simp only [FiniteMin.faceP,← map_pow,Matrix.toEuclideanCLM_toLp,T]
  have hd : FiniteMin.dB (T B) Hc (WithLp.toLp 2 y)=bil (Bᵀ*Hm+Hm*B) y y := by
    have e : Hc=T Hm := by simp [Hm]
    rw [FiniteMin.dB,e,← ContinuousLinearMap.star_eq_adjoint,hstar,← map_mul,← map_mul,← map_add,
      Matrix.inner_toEuclideanCLM,bil_dot]
  have hs : bil (Bᵀ*((1/2:ℝ) • (Hm+Hmᵀ))+((1/2:ℝ) • (Hm+Hmᵀ))*B) y y=bil (Bᵀ*Hm+Hm*B) y y := by
    have t : bil (Bᵀ*Hmᵀ+Hmᵀ*B) y y=bil (Bᵀ*Hm+Hm*B) y y := by
      rw [← bil_transpose]; congr 1
      rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,add_comm]
    rw [mul_smul_comm,smul_mul_assoc,← smul_add,bil_smul,mul_add,add_mul,
      show Bᵀ*Hm+Bᵀ*Hmᵀ+(Hm*B+Hmᵀ*B)=(Bᵀ*Hm+Hm*B)+(Bᵀ*Hmᵀ+Hmᵀ*B) by abel,bil_add,t]; ring
  have := h (WithLp.toLp 2 y)
  simp only [hp,hd] at this
  simp only [faceMom_eq,hs]
  simpa [pow_zero,one_mulVec] using this

theorem faceMom_sq (hn : 0<n) (U : Matrix I I ℝ) (y : J → ℝ) (l : ℕ) :
    faceMom U y l^2=bil faceGamma ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y) ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y) := by
  set v := (((energyDriftMatrix U)ᵀ)^l) *ᵥ y
  rw [faceMom_eq,EuclideanSpace.norm_sq_eq,faceGamma_diag]
  simp only [WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mulVec_diagonal,bil,diagonal_apply,mul_ite,mul_zero,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun j _ => ?_
  rcases j with j|j
  · simp
  · simp only [Sum.elim_inr]
    have := friction_sq (n:=n) (M:=M) hn j
    calc (friction j*v (Sum.inr j))^2=(friction j*friction j)*v (Sum.inr j)^2 := by ring
      _=_ := by rw [this]; ring

/-- **The face band absorbed** (le:dir-transport with eq:dir-S, one leg): if
`n⟨y,D_BA y⟩≤⟨y,Yy⟩+nC_n∑_{l≤q}‖ΓB^ly‖²` and `H_b,C_b` are those of `slab_boundary` with precision
`δ'`, then `S=I+τ(A-C_nH_b+δ_b(B^{q+1})^TB^{q+1})` with `2δ_b≥C_nδ'` and `τC_nC_b≤1` has
`n⟨y,D_BS y⟩≤τ⟨y,Yy⟩-n‖Γy‖²`. -/
theorem band_absorb (hn : 0<n) {U : Matrix I I ℝ} (hU : Uᵀ=U) (A Y H : Matrix J J ℝ) {q : ℕ}
    {Cn Cb δ' δb τ : ℝ} (hCn : 0 ≤ Cn) (hτ : 0 ≤ τ) (hδb : Cn*δ' ≤ 2*δb) (hτC : τ*Cn*Cb ≤ 1)
    (hleg : ∀ y : J → ℝ,(n:ℝ)*bil (((energyDriftMatrix U)ᵀ)ᵀ*A+A*(energyDriftMatrix U)ᵀ) y y ≤
      bil Y y y+(n:ℝ)*Cn*∑ l ∈ range (q+1),faceMom U y l^2)
    (hbd : ∀ y : J → ℝ,∑ l ∈ range (q+1),faceMom U y l^2 ≤ Cb*faceMom U y 0^2+δ'*faceMom U y (q+1)^2+
        bil (((energyDriftMatrix U)ᵀ)ᵀ*H+H*(energyDriftMatrix U)ᵀ) y y) (y : J → ℝ) :
    let B := (energyDriftMatrix U)ᵀ
    let S := 1+τ • (A-Cn • H+δb • ((B^(q+1))ᵀ*B^(q+1)))
    (n:ℝ)*bil (Bᵀ*S+S*B) y y ≤ τ*bil Y y y-(n:ℝ)*faceMom U y 0^2 := by
  intro B S
  have hBB : Bᵀ+B=(-2:ℝ) • faceGamma := by
    simp only [B,transpose_transpose]; rw [add_comm]; exact drift_add_transpose hU
  set N := B^(q+1)
  have hcomm : Bᵀ*Nᵀ=Nᵀ*Bᵀ := by
    rw [← transpose_mul,← transpose_mul]; congr 1; simp only [N]; rw [← pow_succ,← pow_succ']
  have hP : Bᵀ*(Nᵀ*N)+(Nᵀ*N)*B=Nᵀ*((-2:ℝ) • faceGamma)*N := by
    rw [← hBB,← Matrix.mul_assoc,hcomm,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2; simp only [N]; rw [← pow_succ,← pow_succ']
  have e0 : bil (Bᵀ+B) y y=-2*faceMom U y 0^2 := by
    rw [hBB,bil_smul,faceMom_sq hn,pow_zero,one_mulVec]
  have eh : bil (Bᵀ*(Nᵀ*N)+(Nᵀ*N)*B) y y=-2*faceMom U y (q+1)^2 := by
    rw [hP,Matrix.mul_smul,Matrix.smul_mul,bil_smul,bil_conj,faceMom_sq hn]
  have ex : Bᵀ*S+S*B=(Bᵀ+B)+τ • (Bᵀ*A+A*B)-(τ*Cn) • (Bᵀ*H+H*B)+(τ*δb) • (Bᵀ*(Nᵀ*N)+(Nᵀ*N)*B) := by
    simp only [S,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,smul_add,smul_sub,smul_smul]
    abel
  rw [ex,bil_add,bil_sub,bil_add,bil_smul,bil_smul,bil_smul,e0,eh]
  have l1 := hleg y
  have l2 := hbd y
  have F0 := sq_nonneg (faceMom U y 0)
  have Fh := sq_nonneg (faceMom U y (q+1))
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
  set D := bil (Bᵀ*H+H*B) y y
  set Sg := ∑ l ∈ range (q+1),faceMom U y l^2
  have a1 : (n:ℝ)*τ*Cn*Sg ≤ (n:ℝ)*τ*Cn*(Cb*faceMom U y 0^2+δ'*faceMom U y (q+1)^2+D) :=
    mul_le_mul_of_nonneg_left l2 (by positivity)
  have a2 : (n:ℝ)*τ*(bil (Bᵀ*A+A*B) y y) ≤ τ*(bil Y y y+(n:ℝ)*Cn*Sg) := by
    have := mul_le_mul_of_nonneg_left l1 hτ; linarith
  have a3 : (n:ℝ)*τ*Cn*Cb*faceMom U y 0^2 ≤ (n:ℝ)*faceMom U y 0^2 := by
    have := mul_le_mul_of_nonneg_right hτC (mul_nonneg hn' F0); nlinarith
  have a4 : (n:ℝ)*τ*(Cn*δ')*faceMom U y (q+1)^2 ≤ (n:ℝ)*τ*(2*δb)*faceMom U y (q+1)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδb (by positivity)) Fh
  nlinarith

end
end SlabHeat3D
