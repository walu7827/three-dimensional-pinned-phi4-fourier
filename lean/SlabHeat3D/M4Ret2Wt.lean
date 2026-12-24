import SlabHeat3D.M4Ret2CommJ

/-!
# M4, pr:dir-energy: adding the second-line correction `K/n` to the one-leg weight

The second line of le:dir-return keeps the exact commutator `b_0∑_h⟨S_{≠h}φ[J,H]_h⟩`; it is cancelled by
putting `\frac1n\mathrm{sym}K` into the weight (as `hcorr` for the first line). On one leg, if the old
symmetric weight `S` satisfies the transport inequality `nD_BS-S'≤Y`, then `S+\frac1n\mathrm{sym}K`
satisfies it with `Y+(B^TK+KB)-\frac1n\mathrm{sym}K'`, stays symmetric, and its two-sided bounds move by
`κ/n` (`weight_corr`). The tensor step `tensor_step` then applies unchanged.
-/

namespace SlabHeat3D
open Finset Matrix

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- The symmetric part. -/
noncomputable def symP (A : Matrix J J ℝ) : Matrix J J ℝ := (1/2:ℝ) • (A+Aᵀ)

theorem symP_tr (A : Matrix J J ℝ) : (symP A)ᵀ=symP A := by
  simp only [symP,transpose_smul,transpose_add,transpose_transpose]; rw [add_comm]

theorem edLin {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {K : ℝ → Matrix J J ℝ} {K' : Matrix J J ℝ} {t c : ℝ}
    (hS : EDeriv S S' t) (hK : EDeriv K K' t) :
    EDeriv (fun t => S t+c • symP (K t)) (S'+c • symP K') t := by
  intro i j
  have h1 := hK i j; have h2 := hK j i
  simp only [symP,add_apply,smul_apply,transpose_apply,smul_eq_mul]
  exact (hS i j).add (((h1.add h2).const_mul (1/2)).const_mul c)

/-- **The corrected one-leg weight.** -/
theorem weight_corr {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {K : ℝ → Matrix J J ℝ} {K' : Matrix J J ℝ} {t : ℝ}
    (hS : EDeriv S S' t) (hK : EDeriv K K' t) (hsym : (S t)ᵀ=S t) (B Y : Matrix J J ℝ) {m κ : ℝ} (hm : 0 < m)
    (hκ : ∀ y,|bil (K t) y y| ≤ κ*∑ x,y x^2)
    (hleg : ∀ y,bil (m • (Bᵀ*S t+S t*B)-S') y y ≤ bil Y y y) :
    let Sn := fun t => S t+(1/m) • symP (K t)
    let Sn' := S'+(1/m) • symP K'
    (Sn t)ᵀ=Sn t ∧ EDeriv Sn Sn' t ∧
    (∀ y,|bil (Sn t) y y-bil (S t) y y| ≤ κ/m*∑ x,y x^2) ∧
    ∀ y,bil (m • (Bᵀ*Sn t+Sn t*B)-Sn') y y ≤ bil (Y+(Bᵀ*K t+K t*B)-(1/m) • symP K') y y := by
  intro Sn Sn'
  refine ⟨?_,edLin hS hK,fun y => ?_,fun y => ?_⟩
  · simp only [Sn,transpose_add,transpose_smul,hsym,symP_tr]
  · simp only [Sn,bil_add,bil_smul,add_sub_cancel_left]
    have : bil (symP (K t)) y y=bil (K t) y y := bil_symm_part _ y
    rw [this,abs_mul,abs_of_pos (by positivity),div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
    rw [div_le_div_iff_of_pos_right hm]; exact hκ y
  · have e : m • (Bᵀ*Sn t+Sn t*B)-Sn'=(m • (Bᵀ*S t+S t*B)-S')+(Bᵀ*symP (K t)+symP (K t)*B)-(1/m) • symP K' := by
      simp only [Sn,Sn',mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul]
      simp only [mul_one_div_cancel hm.ne',one_smul]; abel
    have hD : bil (Bᵀ*symP (K t)+symP (K t)*B) y y=bil (Bᵀ*K t+K t*B) y y := by
      simp only [symP]; exact drift_symm_part (K t) B y
    have L : bil ((m • (Bᵀ*S t+S t*B)-S')+(Bᵀ*symP (K t)+symP (K t)*B)-(1/m) • symP K') y y=
        bil (m • (Bᵀ*S t+S t*B)-S') y y+bil (Bᵀ*symP (K t)+symP (K t)*B) y y-bil ((1/m) • symP K') y y := by
      rw [bil_sub,bil_add]
    have R : bil (Y+(Bᵀ*K t+K t*B)-(1/m) • symP K') y y=
        bil Y y y+bil (Bᵀ*K t+K t*B) y y-bil ((1/m) • symP K') y y := by
      rw [bil_sub,bil_add]
    rw [e,L,R,hD]
    linarith [hleg y]

end SlabHeat3D
