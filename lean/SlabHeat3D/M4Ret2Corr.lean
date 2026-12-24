import SlabHeat3D.M4Ret2TenS

/-!
# M4, le:dir-return second line: the commutator part and the energy correction `K/n`

directional.tex (P2) and pr:dir-energy. The second line of le:dir-return keeps the exact commutator
`b_0∑_h⟨S_{≠h}[J,K]_h⟩_Z`, which is `O(1)` and not small. Along `Z'=n𝖢Z` it is the derivative of the
correction `\frac{b_0}n∑_h⟨S_{≠h}K_h⟩_Z` up to the generator perturbation and the cross terms with
`D_BS` on the other legs (`corr_drift`): this is the deviation already recorded for the first line,
the correction `H/n` in the weight.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- **The generator on the correction**: with `X=S_{≠h}K_h`,
`⟨X𝖢Z,Z⟩+⟨XZ,𝖢Z⟩=⟨S_{≠h}(B^TK+KB)_h⟩_Z+∑_{r≠h}⟨K_hS_{≠h,r}(B^TS+SB)_r⟩_Z`. -/
theorem corr_drift (S K B : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    inner ℝ (prodOp (update (fun _ => S) h K) (cSum B Z)) Z+inner ℝ (prodOp (update (fun _ => S) h K) Z) (cSum B Z)=
      wLeg S h (Bᵀ*K+K*B) Z+∑ r ∈ univ.erase h,
        inner ℝ (prodOp (update (update (fun _ => S) h K) r 1) (legOp (Bᵀ*S+S*B) r Z)) Z := by
  rw [drift_tensor,← add_sum_erase _ _ (mem_univ h)]
  congr 1
  · simp only [update_self,update_idem]; rfl
  · refine sum_congr rfl fun r hr => ?_
    rw [update_of_ne (ne_of_mem_erase hr)]

/-- With the generator split `B=J+P` and `J^T=-J`: `B^TK+KB=-[J,K]+(P^TK+KP)`. -/
theorem drift_splitJ {J' P K : Matrix J J ℝ} (hJ : J'ᵀ=-J') :
    (J'+P)ᵀ*K+K*(J'+P)=-(J'*K-K*J')+(Pᵀ*K+K*P) := by
  rw [transpose_add,hJ]; noncomm_ring

section HmC
open EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ} {c : SlabGrid n M → Bool → Bool → ℂ}

theorem HmC_actL (hc : ∀ k s s',c (-k) (!s) (!s')=conj (c k s s')) :
    ActL pe (HmC (n:=n) (M:=M) ν c) fun β β' => if β'=flipS β then offC ν c β else 0 := by
  intro β y
  rw [HmC_act hc]
  simp only [ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true]

/-- **`H_c` is bounded on tensors** by the sup of the off-diagonal symbol over `2Ω`. -/
theorem HmC_leg_norm (hc : ∀ k s s',c (-k) (!s) (!s')=conj (c k s s')) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ β,‖offC (n:=n) (M:=M) ν c β‖ ≤ G) {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖legOp (HmC (n:=n) (M:=M) ν c) i Z‖ ≤ G*‖Z‖ := by
  have h2 : ‖legOp (HmC (n:=n) (M:=M) ν c) i Z‖^2 ≤ (G*‖Z‖)^2 := by
    have e : ∑ α,‖tcoef pe Z α‖^2=∑ α,‖tcoef pe Z (legFlipE (n:=n) (M:=M) i α)‖^2 :=
      ((legFlipE i).sum_comp (fun α => ‖tcoef pe Z α‖^2)).symm
    rw [mul_pow,tparseval pe_orth pe_compl Z,e,tparseval pe_orth pe_compl,mul_sum]
    have hco : ∀ α,tcoef pe (legOp (HmC (n:=n) (M:=M) ν c) i Z) α=offC ν c (α i)*tcoef pe Z (legFlip i α) := by
      intro α
      rw [tcoef_act (HmC_actL hc) i Z α]
      simp only [ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,legFlip]
    simp only [hco]
    refine sum_le_sum fun α _ => ?_
    rw [norm_mul,mul_pow]
    have := hG (α i)
    gcongr
    exact le_of_eq rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hG0 (norm_nonneg Z)) two_ne_zero).1 h2

/-- The off-diagonal symbol is at most `|c|/(2ν)`. -/
theorem offC_norm (hν : 0<ν) {G : ℝ} (hG : ∀ k s s',‖c k s s'‖ ≤ G) (β : SlabGrid n M × Bool) :
    ‖offC ν c β‖ ≤ G/(2*ν) := by
  have hW0 : ν ≤ bareFrequency ν (gridPoint 0 β.1) := omega_ge hν _
  unfold offC
  rw [lam_flip,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs : |waveSign β.2| = 1 := by cases β.2 <;> simp [waveSign]
  rw [abs_mul,abs_mul,hs,abs_of_pos (hν.trans_le hW0),abs_two,mul_one]
  have h0 : 0 ≤ G := (norm_nonneg _).trans (hG β.1 β.2 (!β.2))
  calc _ ≤ G/(2*bareFrequency ν (gridPoint 0 β.1)) :=
        div_le_div_of_nonneg_right (hG _ _ _) (by linarith)
    _ ≤ G/(2*ν) := div_le_div_of_nonneg_left h0 (by positivity) (by linarith)

end HmC

end SlabHeat3D
