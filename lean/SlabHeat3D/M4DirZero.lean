import SlabHeat3D.M4DirAbsorb

/-!
# M4: the realization against the readout `[a]_i` at zeroth order

directional.tex, "Realization of a directional weight": "We write `[a]_i` for the symmetric product of
the position factors and the periodically sampled wave-number factors on leg `i`. On the tensors `Z_i`
the two differ by `η_*`, because the kernels can be moved past position multipliers and the slab
changed …". This is used for the term `∂_tS` of le:dir-transport, whose right side reads
`-[∂_ta]_i`.

`per_real_polMat`: the periodic realization `realMat Ω (perK a) (perK b)` is exactly the sampled
multiplier `polMat` of `Ω^2\hat a-isΩ\hat b`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped ComplexConjugate
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The periodic realization is the sampled multiplier**: `A_a=[a]` for translation-invariant
kernels and the bare periodic root. -/
theorem per_real_polMat {ν : ℝ} (hν : 0<ν) (a b : I → ℝ) :
    realMat (bareRoot ν n M) (perK a) (perK b)=polMat (fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1) := by
  set W := bareRoot ν n M
  set P := perK a
  set Q := perK b
  have hW : W=perK (fun d => W d 0) := root_perK hν
  have cP : W*P=P*W := by rw [hW]; exact perK_comm _ _
  have cQ : W*Q=Q*W := by rw [hW]; exact perK_comm _ _
  -- the realization equals its polarization-diagonal half
  have hX : realMat W P Q=(1/2:ℝ) • (realMat W P Q-rotS*realMat W P Q*rotS) := by
    have hG : (1/2:ℝ) • (realMat W P Q-rotS*realMat W P Q*rotS)=
        fromBlocks ((1/2:ℝ) • (W*P*W+(1/2:ℝ) • (W*W*P+P*(W*W)))) ((1/2:ℝ) • (W*Q-(-(Q*W))))
          ((1/2:ℝ) • (-(Q*W)-W*Q)) ((1/2:ℝ) • (W*P*W+(1/2:ℝ) • (W*W*P+P*(W*W)))) := by
      rw [realMat,rotS,fromBlocks_multiply,fromBlocks_multiply]
      ext (i|i) (j|j) <;> simp <;> ring
    rw [hG,realMat]
    have e1 : W*P*W=W*W*P := by rw [Matrix.mul_assoc,← cP,← Matrix.mul_assoc]
    have e2 : P*(W*W)=W*W*P := by rw [← Matrix.mul_assoc,← cP,Matrix.mul_assoc,← cP,← Matrix.mul_assoc]
    rw [e1,e2,← cQ]
    congr 1 <;> module
  have gW := root_char' (n:=n) (M:=M) hν
  have gP := perK_char a
  have gQ := perK_char b
  have h := diag_half_polMat (W*P*W) (W*Q) (-(Q*W)) ((1/2:ℝ) • (W*W*P+P*(W*W)))
    (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)*(perHat a k*(bareFrequency ν (gridPoint 0 k):ℂ)))
    (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)*perHat b k)
    (fun k => -(perHat b k*(bareFrequency ν (gridPoint 0 k):ℂ)))
    (fun k => ((1/2:ℝ):ℂ)*((bareFrequency ν (gridPoint 0 k):ℂ)*((bareFrequency ν (gridPoint 0 k):ℂ)*perHat a k)+
      perHat a k*((bareFrequency ν (gridPoint 0 k):ℂ)*(bareFrequency ν (gridPoint 0 k):ℂ))))
    (fun k => by simp only [W,P,cAct_mul,gW,gP,cAct_smulv,smul_smul])
    (fun k => by simp only [W,Q,cAct_mul,gW,gQ,cAct_smulv,smul_smul]; congr 1; ring)
    (fun k => by simp only [W,Q,cAct_neg,cAct_mul,gW,gQ,cAct_smulv,smul_smul,neg_smul]; congr 2; ring)
    (fun k => by simp only [W,P,cAct_smul,cAct_add,cAct_mul,gW,gP,cAct_smulv,smul_smul,← add_smul]; congr 1; ring)
  have hR : realMat W P Q=fromBlocks (W*P*W) (W*Q) (-(Q*W)) ((1/2:ℝ) • (W*W*P+P*(W*W))) := rfl
  rw [hX]
  rw [← hR] at h
  rw [h]
  congr 1
  funext β
  rw [perReal_eig hν a b β]
  simp only [Pi.smul_apply,smul_eq_mul]
  have o := pe_orth (n:=n) (M:=M) β β
  simp only [if_true] at o
  rw [show ∑ x,conj (pe β x)*(((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1)*pe β x)=
      ((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat a β.1-
      Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat b β.1)*∑ x,conj (pe β x)*pe β x by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring,o,mul_one]

/-- **The realization of symmetric products** (exact): with `S_c=\frac12(Φ_cP+PΦ_c)`,
`A(S_{c_E}P_E,S_{c_O}P_O)` is the symmetric product of the position factors with the periodic
realizations, plus commutators of `Ω` and `Ω^2` with the position multipliers. -/
theorem real_sym (W PE PO : Matrix I I ℝ) (cE cO : ℝ → ℝ) :
    let ΦE := posMul (n:=n) (M:=M) cE
    let ΦO := posMul (n:=n) (M:=M) cO
    realMat W ((1/2:ℝ) • (ΦE*PE+PE*ΦE)) ((1/2:ℝ) • (ΦO*PO+PO*ΦO))=
      (1/2:ℝ) • (posJ cE*realMat W PE 0+realMat W PE 0*posJ cE)+
      (1/2:ℝ) • (posJ cO*realMat W 0 PO+realMat W 0 PO*posJ cO)+
      fromBlocks ((1/2:ℝ) • ((W*ΦE-ΦE*W)*PE*W+W*PE*(ΦE*W-W*ΦE))) ((1/2:ℝ) • ((W*ΦO-ΦO*W)*PO))
        ((1/2:ℝ) • (PO*(W*ΦO-ΦO*W))) ((1/4:ℝ) • ((W*W*ΦE-ΦE*(W*W))*PE+PE*(ΦE*(W*W)-W*W*ΦE))) := by
  intro ΦE ΦO
  simp only [realMat,posJ,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,neg_zero,smul_zero,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  congr 1 <;> module

end
end SlabHeat3D
