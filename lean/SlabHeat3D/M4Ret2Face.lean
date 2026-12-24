import SlabHeat3D.M4Ret2CorrT

/-!
# M4, le:dir-return second line: a face-localized change of the weight inside the kernel

The boundary correction `H_b` of eq:dir-S is a finite sum of forms `P^TΓQ` with the face projector `Γ`
in the middle (`dir_boundary_u`). Inside the kernel the cube difference is linear in
`L-L_0=XΓW`, and a Hadamard product `(XΓW)∘W'` paired with `u,v` splits over face sites `f`:
`|⟨u,((XΓW)∘W')v⟩|≤c_{W'}\sqrt{∑_xw_xu_x^2}\sqrt{c_W∑v^2}`, `w_x=∑_fγ_f^2X_{xf}^2` (`had_face`).
So only a face-weighted norm of the left vector survives, which is the face band of the paper.
-/

namespace SlabHeat3D
open Finset Matrix

/-- **A face-localized Hadamard pairing.** -/
theorem had_face {I K : Type*} [Fintype I] [Fintype K] (X : Matrix I K ℝ) (γ : K → ℝ) (W : Matrix K I ℝ)
    (W' : Matrix I I ℝ) {cW cW' : ℝ} (hW : ∀ y,∑ f,W f y^2 ≤ cW) (hW'0 : 0 ≤ cW')
    (hW' : ∀ a b : I → ℝ,|∑ x,∑ y,a x*W' x y*b y| ≤ cW'*Real.sqrt (∑ x,a x^2)*Real.sqrt (∑ y,b y^2))
    (u v : I → ℝ) :
    |∑ x,∑ y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y| ≤
      cW'*Real.sqrt (∑ x,(∑ f,γ f^2*X x f^2)*u x^2)*Real.sqrt (cW*∑ y,v y^2) := by
  set a : K → I → ℝ := fun f x => u x*(X x f*γ f)
  set b : K → I → ℝ := fun f y => W f y*v y
  have e : ∑ x,∑ y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y=∑ f,∑ x,∑ y,a f x*W' x y*b f y := by
    have h1 : ∀ x y,u x*(∑ f,X x f*γ f*W f y)*W' x y*v y=∑ f,a f x*W' x y*b f y := fun x y => by
      simp only [a,b,mul_sum,sum_mul]; exact sum_congr rfl fun f _ => by ring
    simp only [h1]
    have h2 : ∀ x,∑ y,∑ f,a f x*W' x y*b f y=∑ f,∑ y,a f x*W' x y*b f y := fun x => Finset.sum_comm
    simp only [h2]
    exact Finset.sum_comm
  rw [e]
  have hA : ∑ f,∑ x,a f x^2=∑ x,(∑ f,γ f^2*X x f^2)*u x^2 := by
    simp only [a,sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun f _ => by ring
  have hB : ∑ f,∑ y,b f y^2 ≤ cW*∑ y,v y^2 := by
    simp only [b]; rw [sum_comm,mul_sum]
    refine sum_le_sum fun y _ => ?_
    have : ∑ f,(W f y*v y)^2=(∑ f,W f y^2)*v y^2 := by rw [sum_mul]; exact sum_congr rfl fun f _ => by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (hW y) (sq_nonneg _)
  calc |∑ f,∑ x,∑ y,a f x*W' x y*b f y| ≤ ∑ f,|∑ x,∑ y,a f x*W' x y*b f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ f,cW'*(Real.sqrt (∑ x,a f x^2)*Real.sqrt (∑ y,b f y^2)) :=
        sum_le_sum fun f _ => (hW' (a f) (b f)).trans_eq (by ring)
    _=cW'*∑ f,Real.sqrt (∑ x,a f x^2)*Real.sqrt (∑ y,b f y^2) := by rw [mul_sum]
    _ ≤ cW'*(Real.sqrt (∑ f,∑ x,a f x^2)*Real.sqrt (∑ f,∑ y,b f y^2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW'0
        set A : K → ℝ := fun f => ∑ x,a f x^2
        set Bb : K → ℝ := fun f => ∑ y,b f y^2
        have hA0 : ∀ f,0 ≤ A f := fun f => sum_nonneg fun _ _ => sq_nonneg _
        have hB0 : ∀ f,0 ≤ Bb f := fun f => sum_nonneg fun _ _ => sq_nonneg _
        have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun f => Real.sqrt (A f)) (fun f => Real.sqrt (Bb f))
        simp only [Real.sq_sqrt (hA0 _),Real.sq_sqrt (hB0 _)] at cs
        rw [← Real.sqrt_mul (sum_nonneg fun f _ => hA0 f)]
        exact Real.le_sqrt_of_sq_le cs
    _ ≤ _ := by
        rw [hA,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)) hW'0

section
open scoped Matrix.Norms.L2Operator

theorem en_eq_sqrt {σ : Type*} [Fintype σ] (v : σ → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ σ)‖=Real.sqrt (∑ x,v x^2) := by
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs,sq_abs]

/-- A column is bounded by the operator norm. -/
theorem col_sq_le {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I] (W : Matrix K I ℝ) (y : I) :
    ∑ f,W f y^2 ≤ ‖W‖^2 := by
  have h := W.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single y 1))
  have e : W *ᵥ Pi.single y 1=fun f => W f y := by
    funext f; simp [mulVec,dotProduct,Pi.single_apply]
  have h1 : ‖(WithLp.toLp 2 (Pi.single y (1:ℝ)) : EuclideanSpace ℝ I)‖=1 := by
    rw [en_eq_sqrt]
    have : ∑ x,(Pi.single y (1:ℝ) : I → ℝ) x^2=1 := by simp [Pi.single_apply]
    rw [this,Real.sqrt_one]
  simp only [e,h1,mul_one] at h
  rw [en_eq_sqrt] at h
  have h0 : 0 ≤ Real.sqrt (∑ f,W f y^2) := Real.sqrt_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at this

/-- A bilinear pairing is bounded by the operator norm. -/
theorem pair_le {I : Type*} [Fintype I] [DecidableEq I] (W' : Matrix I I ℝ) (a b : I → ℝ) :
    |∑ x,∑ y,a x*W' x y*b y| ≤ ‖W'‖*Real.sqrt (∑ x,a x^2)*Real.sqrt (∑ y,b y^2) := by
  have e : ∑ x,∑ y,a x*W' x y*b y=∑ x,a x*(W' *ᵥ b) x := by
    simp only [mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  have h1 := sumsq_opn W' b
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ a (W' *ᵥ b)
  have hb0 : 0 ≤ ∑ y,b y^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ha0 : 0 ≤ ∑ x,a x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have q : (∑ x,a x*(W' *ᵥ b) x)^2 ≤ (‖W'‖*Real.sqrt (∑ x,a x^2)*Real.sqrt (∑ y,b y^2))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha0,Real.sq_sqrt hb0]
    calc _ ≤ (∑ x,a x^2)*∑ x,(W' *ᵥ b) x^2 := cs
      _ ≤ (∑ x,a x^2)*(‖W'‖^2*∑ y,b y^2) := mul_le_mul_of_nonneg_left h1 ha0
      _=_ := by ring
  exact abs_le_of_sq_le_sq' q (by positivity) |> abs_le.mpr

end

section
open scoped Matrix.Norms.L2Operator
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem bil_sandwichPQ {K : Type*} [Fintype K] (P Q : Matrix K J ℝ) (D : Matrix K K ℝ) (y : J → ℝ) :
    bil (Pᵀ*D*Q) y y=bil D (P *ᵥ y) (Q *ᵥ y) := by
  rw [bil_dot,bil_dot,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem mul_diag_apply {K : Type*} [Fintype K] [DecidableEq K] (X : Matrix I K ℝ) (γ : K → ℝ) (W : Matrix K I ℝ)
    (x y : I) : (X*diagonal γ*W) x y=∑ f,X x f*γ f*W f y := by
  simp only [mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

/-- **The kernel change for a face-sandwiched weight change** `S-S_0=X_fΓW_f`. -/
theorem ker_face (A : Matrix I I ℝ) {S S0 E Xf Wf : Matrix J J ℝ} {γ : J → ℝ}
    (hS : S-S0=Xf*diagonal γ*Wf) (y : J → ℝ) :
    let L := lineM A (S*E)
    let L0 := lineM A (S0*E)
    let X := rowsF A*Xf
    |bil (kerM A (S*E)*Eᵀ-kerM A (S0*E)*Eᵀ) y y| ≤
      ‖L ⊙ L+L ⊙ L0+L0 ⊙ L0‖*Real.sqrt (∑ x,(∑ f,γ f^2*X x f^2)*((momT : Matrix I J ℝ) *ᵥ y) x^2)*
        Real.sqrt (‖Wf*E*(rowsF A)ᵀ‖^2*∑ x,((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y)) x^2) := by
  intro L L0 X
  have hD : L-L0=X*diagonal γ*(Wf*E*(rowsF A)ᵀ) := by
    simp only [L,L0,X,lineM]
    rw [← Matrix.sub_mul,← Matrix.mul_sub,← Matrix.sub_mul,hS]; simp only [Matrix.mul_assoc]
  have e : kerM A (S*E)*Eᵀ-kerM A (S0*E)*Eᵀ=
      (momT : Matrix I J ℝ)ᵀ*((X*diagonal γ*(Wf*E*(rowsF A)ᵀ)) ⊙ (L ⊙ L+L ⊙ L0+L0 ⊙ L0))*((momT : Matrix I J ℝ)*(Eᵀ : Matrix J J ℝ) : Matrix I J ℝ) := by
    rw [← Matrix.sub_mul,ker_sub,cube_sub]; simp only [Matrix.mul_assoc,L,L0] at hD ⊢; rw [hD]; exact (Matrix.mul_assoc _ _ _).trans (Matrix.mul_assoc _ _ _)
  rw [e,bil_sandwichPQ,bil,← Matrix.mulVec_mulVec]
  have := had_face X γ (Wf*E*(rowsF A)ᵀ) (L ⊙ L+L ⊙ L0+L0 ⊙ L0) (fun y' => col_sq_le _ y') (norm_nonneg _)
    (pair_le _) ((momT : Matrix I J ℝ) *ᵥ y) ((momT : Matrix I J ℝ) *ᵥ (Eᵀ *ᵥ y))
  simp only [hadamard_apply,mul_diag_apply]
  convert this using 3
  ring

end

section
open EulerSum
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem momT_mulVec (y : J → ℝ) (x : I) : ((momT : Matrix I J ℝ) *ᵥ y) x=y (Sum.inr x) := by
  simp [momT,mulVec,dotProduct]

/-- **The face weight is exponentially small in the depth** when the face-sandwiched factor decays
in the face distance. -/
theorem face_w {X : Matrix I J ℝ} {γ : J → ℝ} {Lx s : ℝ} (hs : 0<s)
    (hX : ∀ x f,|γ f*X x f| ≤ Lx*Real.exp (-s*faceDist x (jSite f))) (x : I) :
    ∑ f,γ f^2*X x f^2 ≤ 2*Lx^2*faceC (2*s)*Real.exp (-(2*s)*faceDepth x) := by
  have h1 : ∀ f,γ f^2*X x f^2 ≤ Lx^2*Real.exp (-(2*s)*faceDist x (jSite f)) := fun f => by
    have := hX x f
    have h0 : 0 ≤ |γ f*X x f| := abs_nonneg _
    have := pow_le_pow_left₀ h0 this 2
    rw [sq_abs,mul_pow,mul_pow,← Real.exp_nat_mul] at this
    refine this.trans_eq ?_
    congr 2; push_cast; ring
  have hr := face_row (n:=n) (M:=M) (by linarith : 0<2*s) x
  calc _ ≤ ∑ f : J,Lx^2*Real.exp (-(2*s)*faceDist x (jSite f)) := sum_le_sum fun f _ => h1 f
    _=Lx^2*(2*∑ y : I,Real.exp (-(2*s)*faceDist x y)) := by
        rw [← mul_sum,Fintype.sum_sum_type]; simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]; ring
    _ ≤ Lx^2*(2*(Real.exp (-(2*s)*faceDepth x)*faceC (2*s))) := by gcongr
    _=_ := by ring

/-- **An exponential depth weight is a face band plus a small tail.** -/
theorem depth_band {c : ℝ} (hc : 0 ≤ c) (R : ℕ) (y : J → ℝ) :
    ∑ x : I,Real.exp (-c*faceDepth x)*y (Sum.inr x)^2 ≤
      Real.exp (-c*R)*∑ z,y z^2+bil (faceBand (n:=n) (M:=M) R) y y := by
  rw [faceBand_bil,Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  have h0 : 0 ≤ Real.exp (-c*R)*∑ l : I,y (Sum.inl l)^2 :=
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∑ l : I,(if faceDepth (jSite (Sum.inl l : J))<R then y (Sum.inl l)^2 else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> simp [sq_nonneg]
  have h2 : ∑ x : I,Real.exp (-c*faceDepth x)*y (Sum.inr x)^2 ≤
      Real.exp (-c*R)*∑ x : I,y (Sum.inr x)^2+
        ∑ x : I,(if faceDepth (jSite (Sum.inr x : J))<R then y (Sum.inr x)^2 else 0) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    simp only [jSite,Sum.elim_inr,id]
    have hy := sq_nonneg (y (Sum.inr x))
    split_ifs with h
    · have : Real.exp (-c*faceDepth x) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : (0:ℝ) ≤ faceDepth x := Nat.cast_nonneg _
        nlinarith)
      nlinarith [(Real.exp_pos (-c*R)).le]
    · have : Real.exp (-c*faceDepth x) ≤ Real.exp (-c*R) := Real.exp_le_exp.mpr (by
        have : (R:ℝ) ≤ faceDepth x := by exact_mod_cast (not_lt.mp h)
        nlinarith)
      nlinarith
  linarith

end

end SlabHeat3D
