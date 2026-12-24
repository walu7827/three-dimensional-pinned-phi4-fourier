import SlabHeat3D.M4Ret2FaceD
import SlabHeat3D.Bulk205Product

/-!
# M4, le:dir-return second line: the boundary correction inside the kernel costs only the face band

eq:dir-S: `H_b` is a finite sum of quadratic forms in face derivatives, `H_b=∑_lc_l\mathrm{faceHM}_l`
(`slab_boundary_u`). Stacking the `2N` terms, `∑_lc_l\mathrm{faceHM}_l=X_s\mathrm{diag}(γ_s)W_s` with
`X_s=((B^p)^T)`, `γ_s=\frac{c_l}2Γ`, `W_s=(B^q)` (`hb_stack`); so `ker_faceK` (the stacked
`ker_face`) applies once to `S-S_0=-τC_nH_b`, the factor `X` decays from the faces (`face_X`, `face_w`), and
`depth_band` turns the face-weighted norm into `e^{-2mR}‖y‖^2+⟨y,F_Ry⟩`: `ker_hb`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

theorem mul_diag_apply' {α β K : Type*} [Fintype K] [DecidableEq K] (X : Matrix α K ℝ) (γ : K → ℝ)
    (W : Matrix K β ℝ) (x : α) (y : β) : (X*diagonal γ*W) x y=∑ f,X x f*γ f*W f y := by
  simp only [mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The stacked `ker_face`**: a weight change `X_f\mathrm{diag}(γ)W_f` over any index `K`. -/
theorem ker_faceK {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix I I ℝ) {S S0 E : Matrix J J ℝ}
    {Xf : Matrix J K ℝ} {Wf : Matrix K J ℝ} {γ : K → ℝ} {cW : ℝ}
    (hS : S-S0=Xf*diagonal γ*Wf) (hW : ∀ y,∑ f,(Wf*E*(rowsF A)ᵀ) f y^2 ≤ cW) (y : J → ℝ) :
    let L := lineM A (S*E)
    let L0 := lineM A (S0*E)
    let X := rowsF A*Xf
    |bil (kerM A (S*E)*Eᵀ-kerM A (S0*E)*Eᵀ) y y| ≤
      ‖L ⊙ L+L ⊙ L0+L0 ⊙ L0‖*Real.sqrt (∑ x,(∑ f,γ f^2*X x f^2)*((momT : Matrix I J ℝ) *ᵥ y) x^2)*
        Real.sqrt (cW*∑ x,((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y)) x^2) := by
  intro L L0 X
  have hD : L-L0=X*diagonal γ*(Wf*E*(rowsF A)ᵀ) := by
    simp only [L,L0,X,lineM]
    rw [← Matrix.sub_mul,← Matrix.mul_sub,← Matrix.sub_mul,hS]; simp only [Matrix.mul_assoc]
  have e : kerM A (S*E)*Eᵀ-kerM A (S0*E)*Eᵀ=
      (momT : Matrix I J ℝ)ᵀ*((X*diagonal γ*(Wf*E*(rowsF A)ᵀ)) ⊙ (L ⊙ L+L ⊙ L0+L0 ⊙ L0))*
        ((momT : Matrix I J ℝ)*(Eᵀ : Matrix J J ℝ) : Matrix I J ℝ) := by
    rw [← Matrix.sub_mul,ker_sub,cube_sub]; simp only [Matrix.mul_assoc,L,L0] at hD ⊢; rw [hD]
  rw [e,bil_sandwichPQ,bil,← Matrix.mulVec_mulVec]
  have := had_face X γ (Wf*E*(rowsF A)ᵀ) (L ⊙ L+L ⊙ L0+L0 ⊙ L0) hW (norm_nonneg _)
    (pair_le _) ((momT : Matrix I J ℝ) *ᵥ y) ((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y))
  simp only [hadamard_apply,mul_diag_apply']
  refine le_of_eq_of_le ?_ this
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

/-- The two exponents of a stacked term. -/
def stP (l : ℕ) (b : Bool) : ℕ := if b then l else l+1
def stQ (l : ℕ) (b : Bool) : ℕ := if b then l+1 else l

/-- The stacked factors. -/
def stX (B : Matrix J J ℝ) (N : ℕ) : Matrix J ((Fin N × Bool) × J) ℝ :=
  Matrix.of fun a k => ((B^(stP k.1.1 k.1.2))ᵀ) a k.2
def stW (B : Matrix J J ℝ) (N : ℕ) : Matrix ((Fin N × Bool) × J) J ℝ :=
  Matrix.of fun k e => (B^(stQ k.1.1 k.1.2)) k.2 e
def stG (N : ℕ) (c : ℕ → ℝ) : (Fin N × Bool) × J → ℝ := fun k => c k.1.1/2*Sum.elim (0 : I → ℝ) friction k.2

/-- **Stacking** `∑_{l<N}c_l\mathrm{faceHM}_l=X_s\mathrm{diag}(γ_s)W_s`. -/
theorem hb_stack (B : Matrix J J ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ∑ l ∈ range N,c l • faceHM B l=(stX B N*(diagonal (stG N c) : Matrix ((Fin N × Bool) × J) ((Fin N × Bool) × J) ℝ) :
      Matrix J ((Fin N × Bool) × J) ℝ)*stW B N := by
  ext a e
  rw [mul_diag_apply',Fintype.sum_prod_type,Fintype.sum_prod_type,Matrix.sum_apply,Finset.sum_range]
  simp only [stX,stW,stG,Matrix.of_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  simp only [faceHM,smul_apply,add_apply,smul_eq_mul,faceGamma_diag,mul_diag_apply',stP,stQ,if_true,
    Bool.false_eq_true,if_false,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  ring

theorem sqrt_amgm {P Q η : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hη : 0<η) :
    Real.sqrt P*Real.sqrt Q ≤ (P/η+η*Q)/2 := by
  have hu := Real.sq_sqrt hP
  have hv := Real.sq_sqrt hQ
  have h := sq_nonneg (Real.sqrt P-η*Real.sqrt Q)
  rw [sub_sq,mul_pow,hu,hv] at h
  rw [div_add' _ _ _ hη.ne',div_div,le_div_iff₀ (by positivity)]
  nlinarith

theorem stW_apply (B E : Matrix J J ℝ) (Rt : Matrix J I ℝ) (N : ℕ) (k : (Fin N × Bool) × J) (y : I) :
    (stW B N*E*Rt) k y=(B^(stQ k.1.1 k.1.2)*E*Rt) k.2 y := by
  simp only [mul_apply,stW,Matrix.of_apply]

theorem stX_apply (A : Matrix I I ℝ) (B : Matrix J J ℝ) (N : ℕ) (x : I) (k : (Fin N × Bool) × J) :
    (rowsF A*stX B N) x k=(rowsF A*(B^(stP k.1.1 k.1.2))ᵀ) x k.2 := by
  simp only [mul_apply,stX,Matrix.of_apply]

theorem stPQ_le {N : ℕ} (l : Fin N) (b : Bool) : stP l b ≤ N ∧ stQ l b ≤ N := by
  have := l.isLt
  unfold stP stQ; cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

/-- **The boundary correction inside the kernel costs only the face band.** For
`S-S_0=∑_{l<N}c_l\mathrm{faceHM}_l` with `|c_l|≤K_c`, face-decaying `X_k=r_A(B^k)^T` and bounded
`B^kEr_A^T` (`k≤N`), and any `η>0`, `R`:
`|⟨y,(K(S)-K(S_0))y⟩|≤\frac{3ℓ^2}2[(ηc_W+C_fe^{-2mR}/η)‖y‖^2+\frac{C_f}η⟨y,F_Ry⟩]`. -/
theorem ker_hb (A : Matrix I I ℝ) {S S0 E B : Matrix J J ℝ} {N : ℕ} {c : ℕ → ℝ} {Kc Lx wB ℓ mr η : ℝ}
    (hm : 0 < mr) (hLx : 0 ≤ Lx) (hη : 0 < η) (hℓ : 0 ≤ ℓ)
    (hS : S-S0=∑ l ∈ range N,c l • faceHM B l) (hc : ∀ l,|c l| ≤ Kc)
    (hX : ∀ k ≤ N,∀ x f,|(rowsF A*(B^k)ᵀ) x f| ≤ Lx*Real.exp (-(mr*coordDist (Sum.inl x) f)))
    (hW : ∀ k ≤ N,‖B^k*E*(rowsF A)ᵀ‖ ≤ wB)
    (hL : ‖lineM A (S*E)‖ ≤ ℓ) (hL0 : ‖lineM A (S0*E)‖ ≤ ℓ) (hE : ‖E‖ ≤ 1) (R : ℕ) (y : J → ℝ) :
    let cW := 2*N*wB^2
    let Cf := 2*N*(Kc/2)^2*(2*(2*Lx)^2*faceC (2*mr))
    |bil (kerM A (S*E)*Eᵀ-kerM A (S0*E)*Eᵀ) y y| ≤
      3*ℓ^2/2*((η*cW+Cf*Real.exp (-(2*mr)*R)/η)*∑ z,y z^2+Cf/η*bil (faceBand (n:=n) (M:=M) R) y y) := by
  intro cW Cf
  have hKc : 0 ≤ Kc := (abs_nonneg _).trans (hc 0)
  have hfc := (faceC_pos (show 0<2*mr by positivity)).le
  have hCf : 0 ≤ Cf := by positivity
  have hcard : (Fintype.card (Fin N × Bool):ℝ)=2*N := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; push_cast; ring
  -- the W side
  have hWs : ∀ z : I,∑ k,(stW B N*E*(rowsF A)ᵀ) k z^2 ≤ cW := by
    intro z
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _x : Fin N × Bool,wB^2 := sum_le_sum fun k _ =>
            ((sum_congr rfl fun f _ => by rw [stW_apply]).trans_le (col_sq_le _ z)).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hW _ (stPQ_le k.1 k.2).2) 2)
      _ = cW := by rw [sum_const,card_univ,nsmul_eq_mul,hcard]
  have key := ker_faceK A (hS.trans (hb_stack B N c)) hWs y
  -- the X side
  have hXs : ∀ x : I,∑ k,stG N c k^2*(rowsF A*stX B N) x k^2 ≤ Cf*Real.exp (-(2*mr)*faceDepth x) := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [stX_apply,stG]
    have h1 : ∀ k : Fin N × Bool,∑ f : J,(c k.1/2*Sum.elim (0 : I → ℝ) friction f)^2*
        (rowsF A*(B^(stP k.1 k.2))ᵀ) x f^2 ≤ (Kc/2)^2*(2*(2*Lx)^2*faceC (2*mr)*Real.exp (-(2*mr)*faceDepth x)) := by
      intro k
      have fw := face_w (X:=rowsF A*(B^(stP k.1 k.2))ᵀ) (γ:=Sum.elim (0 : I → ℝ) friction) hm
        (fun x f => face_X hm.le hLx (hX _ (stPQ_le k.1 k.2).1) x f) x
      have hck : (c k.1/2)^2 ≤ (Kc/2)^2 := by
        have h := abs_le.mp (hc k.1)
        exact sq_le_sq' (by linarith [h.1]) (by linarith [h.2])
      calc _ = (c k.1/2)^2*∑ f : J,Sum.elim (0 : I → ℝ) friction f^2*(rowsF A*(B^(stP k.1 k.2))ᵀ) x f^2 := by
            rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
        _ ≤ (Kc/2)^2*(2*(2*Lx)^2*faceC (2*mr)*Real.exp (-(2*mr)*faceDepth x)) :=
            mul_le_mul hck fw (sum_nonneg fun _ _ => by positivity) (by positivity)
    refine (sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,hcard]; ring
  -- assemble
  set P := ∑ x,(∑ k,stG N c k^2*(rowsF A*stX B N) x k^2)*((momT : Matrix I J ℝ) *ᵥ y) x^2
  set Q := cW*∑ x,((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y)) x^2
  have hP0 : 0 ≤ P := sum_nonneg fun x _ => mul_nonneg (sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  have hP : P ≤ Cf*(Real.exp (-(2*mr)*R)*∑ z,y z^2+bil (faceBand (n:=n) (M:=M) R) y y) := by
    have db := depth_band (n:=n) (M:=M) (show 0 ≤ 2*mr by positivity) R y
    calc P ≤ ∑ x,Cf*Real.exp (-(2*mr)*faceDepth x)*y (Sum.inr x)^2 := by
          refine sum_le_sum fun x _ => ?_
          rw [momT_mulVec]; exact mul_le_mul_of_nonneg_right (hXs x) (sq_nonneg _)
      _ = Cf*∑ x,Real.exp (-(2*mr)*faceDepth x)*y (Sum.inr x)^2 := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left db hCf
  have hcW : 0 ≤ cW := by positivity
  have hQ0 : 0 ≤ Q := mul_nonneg hcW (sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : Q ≤ cW*∑ z,y z^2 := by
    refine mul_le_mul_of_nonneg_left ?_ hcW
    have h1 : ∑ x,((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y)) x^2 ≤ ∑ z,(Eᵀ *ᵥ y) z^2 := by
      simp only [momT_mulVec]
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    have h2 := sumsq_opn Eᵀ y
    rw [opn_tr] at h2
    have h3 : ‖E‖^2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hE 2; rwa [one_pow] at this
    have h4 : ‖E‖^2*∑ z,y z^2 ≤ ∑ z,y z^2 := mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h3
    linarith
  have hc3 : ‖lineM A (S*E) ⊙ lineM A (S*E)+lineM A (S*E) ⊙ lineM A (S0*E)+lineM A (S0*E) ⊙ lineM A (S0*E)‖ ≤
      3*ℓ^2 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (lineM A (S*E) ⊙ lineM A (S*E)) (lineM A (S*E) ⊙ lineM A (S0*E))
    have h1 := had_norm205 (lineM A (S*E)) (lineM A (S*E))
    have h2 := had_norm205 (lineM A (S*E)) (lineM A (S0*E))
    have h3 := had_norm205 (lineM A (S0*E)) (lineM A (S0*E))
    have := mul_le_mul hL hL (norm_nonneg _) hℓ
    have := mul_le_mul hL hL0 (norm_nonneg _) hℓ
    have := mul_le_mul hL0 hL0 (norm_nonneg _) hℓ
    nlinarith
  have hb := sqrt_amgm (P:=Cf*(Real.exp (-(2*mr)*R)*∑ z,y z^2+bil (faceBand (n:=n) (M:=M) R) y y))
    (Q:=cW*∑ z,y z^2) (hP0.trans hP) (hQ0.trans hQ) hη
  have hsP := Real.sqrt_le_sqrt hP
  have hsQ := Real.sqrt_le_sqrt hQ
  have hprod : Real.sqrt P*Real.sqrt Q ≤ Real.sqrt (Cf*(Real.exp (-(2*mr)*R)*∑ z,y z^2+
      bil (faceBand (n:=n) (M:=M) R) y y))*Real.sqrt (cW*∑ z,y z^2) :=
    mul_le_mul hsP hsQ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn0 : 0 ≤ Real.sqrt P*Real.sqrt Q := by positivity
  have fin : ‖lineM A (S*E) ⊙ lineM A (S*E)+lineM A (S*E) ⊙ lineM A (S0*E)+lineM A (S0*E) ⊙ lineM A (S0*E)‖*
      Real.sqrt P*Real.sqrt Q ≤ 3*ℓ^2*((Cf*(Real.exp (-(2*mr)*R)*∑ z,y z^2+bil (faceBand (n:=n) (M:=M) R) y y)/η+
        η*(cW*∑ z,y z^2))/2) := by
    rw [mul_assoc]
    exact mul_le_mul hc3 (hprod.trans hb) hn0 (by positivity)
  refine key.trans (fin.trans (le_of_eq ?_))
  field_simp
  ring

end
end SlabHeat3D
