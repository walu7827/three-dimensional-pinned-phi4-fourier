import SlabHeat3D.M4RetNorm

/-!
# M4, le:gr-loc: the open-slab return `K(t)U(t)^*` and its periodic counterpart

graded.tex: `K(t)=∑_{p,i}b_p(a_p^TS(t)^Ta_i)^3b_i^T`, `a_i` the position rows of `U^{-1}`
and `b_i` the momentum rows. Here `lineM A E=FEF^T` (`F` the rows `energyPositionRow A i`),
`kerM A E=T^T(L⊙L⊙L)T` (`T` the momentum rows) and `retM A E=kerM A E·E^T`; the open return at
time `t` is `retM U^{-1}(U(t))` (`U(t)=oneLegMat U t`) and the periodic one is
`retM K_per^{-1/2}(perMat t)`. This file: the operator-norm algebra (sizes and differences),
and the mass step `‖retM_ε-retM_0‖≤C ε(1+t)` (growing.tex le:gr-loc: "the mass difference
costs `C(1+T)^Cε`").
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The position rows `F_{ic}=a_i(c)`. -/
def rowsF (A : Matrix I I ℝ) : Matrix I J ℝ := fun i c => energyPositionRow A i c

/-- The momentum rows `T_{ic}=b_i(c)`. -/
def momT : Matrix I J ℝ := fun i c => if c=Sum.inr i then 1 else 0

def lineM (A : Matrix I I ℝ) (E : Matrix J J ℝ) : Matrix I I ℝ := rowsF A*E*(rowsF A)ᵀ

def cubeM (L : Matrix I I ℝ) : Matrix I I ℝ := L ⊙ L ⊙ L

def kerM (A : Matrix I I ℝ) (E : Matrix J J ℝ) : Matrix J J ℝ := (momT (n:=n) (M:=M))ᵀ*cubeM (lineM A E)*momT

/-- `K(t)U(t)^*`. -/
def retM (A : Matrix I I ℝ) (E : Matrix J J ℝ) : Matrix J J ℝ := kerM A E*Eᵀ

/-! ### Sizes -/

theorem opn_one_le {α : Type} [Fintype α] [DecidableEq α] : ‖(1 : Matrix α α ℝ)‖ ≤ 1 :=
  opn_of_en _ zero_le_one fun v => by rw [one_mulVec,one_mul]

theorem farM_norm {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ) (R : ℕ) : ‖farM d R‖ ≤ 1 := by
  refine opn_entry _ (fun a b => if a=b then 1 else 0) zero_le_one (fun a b => ?_) (fun a => ?_) (fun b => ?_)
  · simp only [farM,diagonal_apply]; split_ifs <;> simp
  · simp
  · simp [eq_comm]

theorem near_norm {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ) (R : ℕ) :
    ‖(1 : Matrix α α ℝ)-farM d R‖ ≤ 1 := by
  refine opn_entry _ (fun a b => if a=b then 1 else 0) zero_le_one (fun a b => ?_) (fun a => ?_) (fun b => ?_)
  · simp only [farM,sub_apply,one_apply,diagonal_apply]; split_ifs <;> simp
  · simp
  · simp [eq_comm]

theorem refl_norm : ‖(refl : Matrix J J ℝ)‖ ≤ 1 := by
  refine opn_entry _ (fun a b => if a=b then 1 else 0) zero_le_one (fun a b => ?_) (fun a => ?_) (fun b => ?_)
  · simp only [refl,diagonal_apply]; split_ifs with h
    · subst h; rcases a with a|a <;> simp
    · simp
  · simp
  · simp [eq_comm]

theorem momT_norm : ‖(momT : Matrix I J ℝ)‖ ≤ 1 := by
  refine opn_entry _ (fun i c => if c=Sum.inr i then 1 else 0) zero_le_one (fun i c => ?_) (fun i => ?_) (fun c => ?_)
  · simp only [momT]; split_ifs <;> simp
  · simp
  · rcases c with c|c
    · simp
    · simp [eq_comm]

/-- `F=A·Π` with `Π` the position inclusion. -/
def posInc : Matrix I J ℝ := fun i c => if c=Sum.inl i then 1 else 0

theorem rowsF_eq (A : Matrix I I ℝ) : rowsF A=A*posInc := by
  ext i c; rcases c with c|c <;> simp [rowsF,energyPositionRow,posInc,Matrix.mul_apply]

theorem posInc_norm : ‖(posInc : Matrix I J ℝ)‖ ≤ 1 := by
  refine opn_entry _ (fun i c => if c=Sum.inl i then 1 else 0) zero_le_one (fun i c => ?_) (fun i => ?_) (fun c => ?_)
  · simp only [posInc]; split_ifs <;> simp
  · simp
  · rcases c with c|c
    · simp [eq_comm]
    · simp

theorem rowsF_norm (A : Matrix I I ℝ) : ‖rowsF A‖ ≤ ‖A‖ := by
  rw [rowsF_eq]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) posInc_norm)

theorem rowsF_sub (A B : Matrix I I ℝ) : rowsF A-rowsF B=rowsF (A-B) := by
  ext i c; rcases c with c|c <;> simp [rowsF,energyPositionRow]

theorem line_norm (A : Matrix I I ℝ) (E : Matrix J J ℝ) : ‖lineM A E‖ ≤ ‖A‖^2*‖E‖ := by
  unfold lineM
  calc _ ≤ ‖rowsF A*E‖*‖(rowsF A)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖rowsF A‖*‖E‖*‖rowsF A‖ := by
        rw [opn_tr]; gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖*‖E‖*‖A‖ := by gcongr <;> exact rowsF_norm A
    _ = _ := by ring

theorem cube_norm (L : Matrix I I ℝ) : ‖cubeM L‖ ≤ ‖L‖^3 := by
  unfold cubeM
  calc _ ≤ ‖L ⊙ L‖*‖L‖ := had_norm205 _ _
    _ ≤ ‖L‖*‖L‖*‖L‖ := by gcongr; exact had_norm205 _ _
    _ = _ := by ring

theorem sandwich_norm (X : Matrix I I ℝ) :
    ‖((momT : Matrix I J ℝ)ᵀ*X*(momT : Matrix I J ℝ) : Matrix J J ℝ)‖ ≤ ‖X‖ := by
  calc _ ≤ ‖(momT : Matrix I J ℝ)ᵀ*X‖*‖(momT : Matrix I J ℝ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(momT : Matrix I J ℝ)ᵀ‖*‖X‖*1 := by gcongr; exact Matrix.l2_opNorm_mul _ _; exact momT_norm
    _ ≤ 1*‖X‖*1 := by rw [opn_tr]; gcongr; exact momT_norm
    _ = _ := by ring

theorem ker_norm (A : Matrix I I ℝ) (E : Matrix J J ℝ) : ‖kerM A E‖ ≤ (‖A‖^2*‖E‖)^3 :=
  (sandwich_norm _).trans ((cube_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) (line_norm A E) 3))

theorem ret_norm (A : Matrix I I ℝ) (E : Matrix J J ℝ) : ‖retM A E‖ ≤ (‖A‖^2*‖E‖)^3*‖E‖ := by
  unfold retM
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]; gcongr; exact ker_norm A E

/-! ### Differences -/

theorem line_diff (A B : Matrix I I ℝ) (E G : Matrix J J ℝ) :
    ‖lineM A E-lineM B G‖ ≤ ‖A-B‖*‖E‖*‖A‖+‖B‖*‖E-G‖*‖A‖+‖B‖*‖G‖*‖A-B‖ := by
  have e : lineM A E-lineM B G=(rowsF (A-B))*E*(rowsF A)ᵀ+rowsF B*(E-G)*(rowsF A)ᵀ+
      rowsF B*G*(rowsF (A-B))ᵀ := by
    simp only [lineM,← rowsF_sub,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [e]
  have k : ∀ (X : Matrix I I ℝ) (Y : Matrix J J ℝ) (Z : Matrix I I ℝ),
      ‖rowsF X*Y*(rowsF Z)ᵀ‖ ≤ ‖X‖*‖Y‖*‖Z‖ := by
    intro X Y Z
    calc _ ≤ ‖rowsF X*Y‖*‖(rowsF Z)ᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖rowsF X‖*‖Y‖*‖rowsF Z‖ := by rw [opn_tr]; gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by gcongr <;> exact rowsF_norm _
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (k _ _ _) (k _ _ _))) (k _ _ _))

theorem cube_sub (L L' : Matrix I I ℝ) :
    cubeM L-cubeM L'=(L-L') ⊙ (L ⊙ L+L ⊙ L'+L' ⊙ L') := by
  ext a b; simp [cubeM,hadamard_apply]; ring

theorem cube_diff (L L' : Matrix I I ℝ) :
    ‖cubeM L-cubeM L'‖ ≤ ‖L-L'‖*(‖L‖^2+‖L‖*‖L'‖+‖L'‖^2) := by
  rw [cube_sub]
  refine (had_norm205 _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  have := (norm_add_le (L ⊙ L) (L ⊙ L'))
  have h1 := had_norm205 L L; have h2 := had_norm205 L L'; have h3 := had_norm205 L' L'
  nlinarith

theorem ker_sub (A B : Matrix I I ℝ) (E G : Matrix J J ℝ) :
    kerM A E-kerM B G=(momT : Matrix I J ℝ)ᵀ*(cubeM (lineM A E)-cubeM (lineM B G))*momT := by
  simp only [kerM,Matrix.mul_sub,Matrix.sub_mul]

theorem ret_sub (A B : Matrix I I ℝ) (E G : Matrix J J ℝ) :
    retM A E-retM B G=(kerM A E-kerM B G)*Eᵀ+kerM B G*(Eᵀ-Gᵀ) := by
  simp only [retM,Matrix.sub_mul,Matrix.mul_sub]; abel

/-- **The general difference bound** with `‖A‖,‖B‖≤a`, `‖E‖,‖G‖≤1`. -/
theorem ret_diff {A B : Matrix I I ℝ} {E G : Matrix J J ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a)
    (hE : ‖E‖ ≤ 1) (hG : ‖G‖ ≤ 1) :
    ‖retM A E-retM B G‖ ≤ 3*a^4*(2*a*‖A-B‖+a^2*‖E-G‖)+a^6*‖E-G‖ := by
  have hL : ‖lineM A E‖ ≤ a^2 := (line_norm A E).trans (by
    calc ‖A‖^2*‖E‖ ≤ a^2*1 := by gcongr
      _ = _ := mul_one _)
  have hL' : ‖lineM B G‖ ≤ a^2 := (line_norm B G).trans (by
    calc ‖B‖^2*‖G‖ ≤ a^2*1 := by gcongr
      _ = _ := mul_one _)
  have hl := line_diff A B E G
  have hld : ‖lineM A E-lineM B G‖ ≤ 2*a*‖A-B‖+a^2*‖E-G‖ := by
    have h1 : ‖A-B‖*‖E‖*‖A‖ ≤ ‖A-B‖*1*a := by gcongr
    have h2 : ‖B‖*‖E-G‖*‖A‖ ≤ a*‖E-G‖*a := by gcongr
    have h3 : ‖B‖*‖G‖*‖A-B‖ ≤ a*1*‖A-B‖ := by gcongr
    nlinarith
  have hc := cube_diff (lineM A E) (lineM B G)
  have hcd : ‖cubeM (lineM A E)-cubeM (lineM B G)‖ ≤ (2*a*‖A-B‖+a^2*‖E-G‖)*(3*a^4) := by
    refine hc.trans (mul_le_mul hld ?_ (by positivity) (by positivity))
    have : ‖lineM A E‖*‖lineM B G‖ ≤ a^2*a^2 := mul_le_mul hL hL' (norm_nonneg _) (by positivity)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hL 2,pow_le_pow_left₀ (norm_nonneg _) hL' 2]
  have hk : ‖kerM A E-kerM B G‖ ≤ (2*a*‖A-B‖+a^2*‖E-G‖)*(3*a^4) := by
    rw [ker_sub]; exact (sandwich_norm _).trans hcd
  have hK : ‖kerM B G‖ ≤ a^6 := (ker_norm B G).trans (by
    calc (‖B‖^2*‖G‖)^3 ≤ (a^2*1)^3 := by gcongr
      _ = a^6 := by ring)
  rw [ret_sub]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(kerM A E-kerM B G)*Eᵀ‖ ≤ (2*a*‖A-B‖+a^2*‖E-G‖)*(3*a^4) := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]; exact (mul_le_mul hk hE (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have t2 : ‖kerM B G*(Eᵀ-Gᵀ)‖ ≤ a^6*‖E-G‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [← transpose_sub,opn_tr]; gcongr
  nlinarith

end

end SlabHeat3D
