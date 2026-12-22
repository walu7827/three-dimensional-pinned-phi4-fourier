import SlabHeat3D.GapFaceSpacing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals

/-! # M3, Lemma gap-face, block norms

Paper (Lemma gap-face): "On the range of `E` one has `m ≥ c_{θ_*}N` and
`t ≥ 1`, so each four-dimensional block of `K_0^{-1}` has norm at most
`CN²/(tm) ≤ C_{θ_*}N`, and `E` commutes with `K_0`. For the face derivative
fix the undifferentiated leg `l`, apply Cauchy–Schwarz in the
differentiated leg `j` with the face amplitudes, and sum over `l` …
With `m ≥ c_{θ_*}N` the sum over `t ≥ 1` of `t^{-2}` gives `C_{θ_*}N`."

In the exact stiffness basis of a mode the energy coordinates of a leg are
`z_j=(Q_j,P_j)` with the harmonic flow `Q̇_j=ω_jP_j`, `Ṗ_j=-ω_jQ_j`,
`ω_j=√λ_j`. A quadratic coefficient on the pair `(j,l)` is a `2×2` array
`X_{ab}` (coefficient of `z_{j,a}z_{l,b}`), orthonormal in the Gaussian
inner product; the Liouville operator acts on it by `liouBlock`. The face
momentum is `Σ_jφ_jP_j` with the face values `φ_j` of the eigenvectors,
so its derivative reads the `P` row. The bounds are stated a priori,
`‖Y‖ ≤ C N‖K_0Y‖` and `‖B_0Y‖ ≤ C√N‖K_0Y‖` for `Y` in the range of `E`,
which is the operator-norm statement since `E` commutes with `K_0`.
-/

namespace SlabHeat3D
open Real Finset

noncomputable section

/-- The Liouville operator of `Q̇_j=aP_j`, `Ṗ_j=-aQ_j`, `Q̇_l=bP_l`,
`Ṗ_l=-bQ_l` on the coefficients of `z_{j,a}z_{l,b}`. -/
def liouBlock (a b : ℝ) (X : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-a*X 1 0-b*X 0 1,-a*X 1 1+b*X 0 0],![a*X 0 0-b*X 1 1,a*X 0 1+b*X 1 0]]

def sq4 (X : Fin 2 → Fin 2 → ℝ) : ℝ := ∑ a,∑ b,X a b^2

theorem sq4_eq (X : Fin 2 → Fin 2 → ℝ) : sq4 X=X 0 0^2+X 0 1^2+X 1 0^2+X 1 1^2 := by
  simp [sq4,Fin.sum_univ_two]; ring

/-- **The four-dimensional block**: `‖K_0X‖ ≥ |ω_j-ω_l|‖X‖`. -/
theorem liouBlock_lower {a b : ℝ} (hab : 0 ≤ a*b) (X : Fin 2 → Fin 2 → ℝ) :
    (a-b)^2*sq4 X ≤ sq4 (liouBlock a b X) := by
  rw [sq4_eq,sq4_eq]
  simp only [liouBlock,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  have key : (-a*X 1 0-b*X 0 1)^2+(-a*X 1 1+b*X 0 0)^2+(a*X 0 0-b*X 1 1)^2+(a*X 0 1+b*X 1 0)^2=
      (a-b)^2*(X 0 0^2+X 0 1^2+X 1 0^2+X 1 1^2)+2*(a*b)*((X 1 0+X 0 1)^2+(X 0 0-X 1 1)^2) := by ring
  rw [key]
  have : 0 ≤ 2*(a*b)*((X 1 0+X 0 1)^2+(X 0 0-X 1 1)^2) := by positivity
  linarith

/-- The `P` row of a block is controlled: `Σ_bX_{1b}² ≤ sq4 X`. -/
theorem prow_le (X : Fin 2 → Fin 2 → ℝ) : (∑ b,X 1 b^2) ≤ sq4 X := by
  rw [sq4_eq]; simp [Fin.sum_univ_two]; nlinarith [sq_nonneg (X 0 0),sq_nonneg (X 0 1)]

/-! ### The operators on a pair of modes -/

variable {N : ℕ}

/-- `K_0` on the pair blocks. -/
def K0 (ω : Fin N → ℝ) (Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ) (j l : Fin N) : Fin 2 → Fin 2 → ℝ :=
  liouBlock (ω j) (ω l) (Y j l)
def pnorm (Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ) : ℝ := ∑ j,∑ l,sq4 (Y j l)
/-- The face momentum derivative in the first leg, for face channels `c`. -/
def B0 {F : Type*} (φ : F → Fin N → ℝ) (Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ) (c : F) (l : Fin N)
    (b : Fin 2) : ℝ := ∑ j,φ c j*Y j l 1 b
def bnorm {F : Type*} [Fintype F] (Z : F → Fin N → Fin 2 → ℝ) : ℝ := ∑ c,∑ l,∑ b,Z c l b^2

/-- **Inverse bound on the range of `E`.** -/
theorem K0_inverse {ω : Fin N → ℝ} (hω : ∀ j l,0 ≤ ω j*ω l) {E : Fin N → Fin N → Prop} {G : ℝ} (hG : 0<G)
    (gap : ∀ j l,E j l → G ≤ |ω j-ω l|) {Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ}
    (hY : ∀ j l,¬E j l → Y j l=0) : G^2*pnorm Y ≤ pnorm (K0 ω Y) := by
  unfold pnorm; rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases e : E j l
  · have g := gap j l e
    have : G^2 ≤ (ω j-ω l)^2 := by rw [← sq_abs (ω j-ω l)]; gcongr
    have s0 : 0 ≤ sq4 (Y j l) := by unfold sq4; positivity
    exact (mul_le_mul_of_nonneg_right this s0).trans (liouBlock_lower (hω j l) _)
  · rw [hY j l e]
    have : sq4 (0 : Fin 2 → Fin 2 → ℝ)=0 := by simp [sq4]
    rw [this,mul_zero]; unfold sq4; positivity

/-- **Face derivative** by Cauchy–Schwarz in the differentiated leg. -/
theorem B0_bound {F : Type*} [Fintype F] {ω : Fin N → ℝ} (hω : ∀ j l,0 ≤ ω j*ω l) {E : Fin N → Fin N → Prop} [DecidableRel E]
    {g : Fin N → Fin N → ℝ} (gpos : ∀ j l,E j l → 0<g j l) (gap : ∀ j l,E j l → g j l ≤ |ω j-ω l|)
    (φ : F → Fin N → ℝ) {S : ℝ}
    (hS : ∀ l,(∑ j ∈ univ.filter (fun j => E j l),(∑ c,φ c j^2)/g j l^2) ≤ S)
    {Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ} (hY : ∀ j l,¬E j l → Y j l=0) :
    bnorm (B0 φ Y) ≤ S*pnorm (K0 ω Y) := by
  rcases Nat.eq_zero_or_pos N with hN|hN
  · subst hN; simp [bnorm,pnorm]
  have S0 : 0 ≤ S := le_trans (sum_nonneg fun j _ =>
    div_nonneg (sum_nonneg fun c _ => sq_nonneg _) (sq_nonneg _)) (hS ⟨0,hN⟩)
  let A (l : Fin N) := univ.filter (fun j => E j l)
  let T (l : Fin N) := ∑ j ∈ A l,(∑ c,φ c j^2)/g j l^2
  let R (l : Fin N) := ∑ j ∈ A l,g j l^2*∑ b,Y j l 1 b^2
  have cs (c : F) (l : Fin N) (b : Fin 2) :
      B0 φ Y c l b^2 ≤ (∑ j ∈ A l,φ c j^2/g j l^2)*∑ j ∈ A l,g j l^2*Y j l 1 b^2 := by
    have e : B0 φ Y c l b=∑ j ∈ A l,(φ c j/g j l)*(g j l*Y j l 1 b) := by
      unfold B0
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · have := (gpos j l h).ne'; field_simp
      · rw [hY j l h]; simp
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    congr 1
    · exact sum_congr rfl fun j _ => by rw [div_pow]
    · exact sum_congr rfl fun j _ => by rw [mul_pow]
  have step1 : bnorm (B0 φ Y) ≤ ∑ l,T l*R l := by
    unfold bnorm
    rw [sum_comm]
    refine sum_le_sum fun l _ => ?_
    calc (∑ c,∑ b,B0 φ Y c l b^2)
        ≤ ∑ c,∑ b,(∑ j ∈ A l,φ c j^2/g j l^2)*∑ j ∈ A l,g j l^2*Y j l 1 b^2 :=
          sum_le_sum fun c _ => sum_le_sum fun b _ => cs c l b
      _ = T l*R l := by
          rw [← sum_mul_sum]
          have eT : T l=∑ c,∑ j ∈ A l,φ c j^2/g j l^2 := by
            simp only [T]; rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            simp only [div_eq_mul_inv]; rw [sum_mul]
          have eR : R l=∑ b,∑ j ∈ A l,g j l^2*Y j l 1 b^2 := by
            simp only [R]; rw [sum_comm]
            exact sum_congr rfl fun j _ => by rw [mul_sum]
          rw [eT,eR]
  have R0 (l : Fin N) : 0 ≤ R l := sum_nonneg fun j _ => by positivity
  have step2 : (∑ l,R l) ≤ pnorm (K0 ω Y) := by
    unfold pnorm
    rw [sum_comm]
    refine sum_le_sum fun l _ => ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => E j l) univ)
      fun j _ _ => by unfold sq4; positivity)
    refine sum_le_sum fun j hj => ?_
    have e := (mem_filter.mp hj).2
    have g2 : g j l^2 ≤ (ω j-ω l)^2 := by
      rw [← sq_abs (ω j-ω l)]; exact pow_le_pow_left₀ (gpos j l e).le (gap j l e) 2
    calc g j l^2*∑ b,Y j l 1 b^2 ≤ (ω j-ω l)^2*sq4 (Y j l) :=
          mul_le_mul g2 (prow_le _) (by positivity) (sq_nonneg _)
      _ ≤ sq4 (K0 ω Y j l) := liouBlock_lower (hω j l) _
  calc bnorm (B0 φ Y) ≤ ∑ l,T l*R l := step1
    _ ≤ ∑ l,S*R l := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hS l) (R0 l)
    _ = S*∑ l,R l := by rw [mul_sum]
    _ ≤ S*pnorm (K0 ω Y) := mul_le_mul_of_nonneg_left step2 S0

/-! ### The sum over `t ≥ 1` of `t^{-2}` -/

theorem inv_sq_sum_succ (M : ℕ) : (∑ t ∈ range (M+1),1/((t:ℝ)+1)^2) ≤ 2-1/((M:ℝ)+1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ]
    have a : (0:ℝ)<(M:ℝ)+1 := by positivity
    have k : 1/(((M+1:ℕ):ℝ)+1)^2 ≤ 1/((M:ℝ)+1)-1/(((M+1:ℕ):ℝ)+1) := by
      push_cast
      rw [div_sub_div _ _ a.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at k ⊢
    linarith

theorem inv_sq_sum (M : ℕ) : (∑ t ∈ range M,1/((t:ℝ)+1)^2) ≤ 2 := by
  rcases M with _|M
  · simp
  · have := inv_sq_sum_succ M
    have : (0:ℝ) ≤ 1/((M:ℝ)+1) := by positivity
    linarith

/-- `Σ_{j≠l}(j-l)^{-2} ≤ 4`. -/
theorem off_inv_sq_sum {N : ℕ} (l : Fin N) :
    (∑ j : Fin N,if j ≠ l then 1/(((j:ℕ):ℝ)-(l:ℕ))^2 else 0) ≤ 4 := by
  have cv : (∑ j : Fin N,if j ≠ l then 1/(((j:ℕ):ℝ)-(l:ℕ))^2 else 0)=
      ∑ j : Fin N,if (j:ℕ) ≠ (l:ℕ) then 1/(((j:ℕ):ℝ)-(l:ℕ))^2 else 0 :=
    sum_congr rfl fun j _ => by simp only [ne_eq,Fin.ext_iff]
  rw [cv,Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≠ (l:ℕ) then 1/((j:ℝ)-(l:ℕ))^2 else 0)]
  · set L := (l:ℕ)
    have hL : L<N := l.isLt
    have split : (∑ j ∈ range N,if j ≠ L then 1/((j:ℝ)-L)^2 else 0)=
        (∑ j ∈ range N,if j<L then 1/((j:ℝ)-L)^2 else 0)+∑ j ∈ range N,if L<j then 1/((j:ℝ)-L)^2 else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j L with c|c|c
      · rw [if_pos (by omega),if_pos c,if_neg (by omega),add_zero]
      · subst c; simp
      · rw [if_pos (by omega),if_neg (by omega),if_pos c,zero_add]
    rw [split]
    have left : (∑ j ∈ range N,if j<L then 1/((j:ℝ)-L)^2 else 0)=∑ t ∈ range L,1/((t:ℝ)+1)^2 := by
      rw [← sum_filter]
      have : (range N).filter (· < L)=range L := by
        ext j; simp only [mem_filter,mem_range]; omega
      rw [this,← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      congr 1
      have : ((L-1-j : ℕ):ℝ)=(L:ℝ)-1-j := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; ring
    have right : (∑ j ∈ range N,if L<j then 1/((j:ℝ)-L)^2 else 0)=∑ t ∈ range (N-(L+1)),1/((t:ℝ)+1)^2 := by
      rw [← sum_filter]
      have : (range N).filter (L < ·)=Ico (L+1) N := by
        ext j; simp only [mem_filter,mem_range,mem_Ico]; omega
      rw [this,sum_Ico_eq_sum_range]
      refine sum_congr rfl fun t _ => ?_
      push_cast; ring_nf
    rw [left,right]
    have := inv_sq_sum L; have := inv_sq_sum (N-(L+1))
    linarith

/-! ### The constants of Lemma gap-face -/

/-- **Lemma gap-face, block norms.** Inputs from Lemma st-spec and the
first assertion: `|ω_j-ω_l| ≥ c t m/N²`, `θ_j ≤ (j+1)π/N`,
`π-θ_j ≤ 2(N-j)π/N`, face amplitudes `Σ_cφ_{cj}² ≤ A²/N`. On the range of
`E` (distinct normal indices, both angles in `[θ_*,π-θ_*]`; the paper's
opposite parity from mirror oddness is used only through `t=|j-l|≥1`):
`‖Y‖ ≤ (πN/(cθ_*))‖K_0Y‖` and `‖B_0Y‖² ≤ 4A²π²N/(cθ_*)²·‖K_0Y‖²`. -/
theorem gap_face_blocks {N : ℕ} (hN : 0<N) {F : Type*} [Fintype F] {θ ω : Fin N → ℝ} {c A θs : ℝ}
    (hc : 0<c) (hθs : 0<θs) (hω : ∀ j,0 ≤ ω j)
    (gapc : ∀ j l : Fin N,c*(|((j:ℕ):ℝ)-(l:ℕ)| *min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*N-(j:ℕ)-(l:ℕ)))/(N:ℝ)^2 ≤
      |ω j-ω l|)
    (up : ∀ j : Fin N,θ j ≤ (((j:ℕ):ℝ)+1)*π/N) (upπ : ∀ j : Fin N,π-θ j ≤ 2*((N:ℝ)-(j:ℕ))*π/N)
    (φ : F → Fin N → ℝ) (amp : ∀ j,(∑ c,φ c j^2) ≤ A^2/N)
    {Y : Fin N → Fin N → Fin 2 → Fin 2 → ℝ}
    (hY : ∀ j l : Fin N,¬(j ≠ l ∧ θs ≤ θ j ∧ θ j ≤ π-θs ∧ θs ≤ θ l ∧ θ l ≤ π-θs) → Y j l=0) :
    pnorm Y ≤ (π*N/(c*θs))^2*pnorm (K0 ω Y) ∧
      bnorm (B0 φ Y) ≤ 4*A^2*π^2*N/(c*θs)^2*pnorm (K0 ω Y) := by
  classical
  set E : Fin N → Fin N → Prop := fun j l =>
    j ≠ l ∧ θs ≤ θ j ∧ θ j ≤ π-θs ∧ θs ≤ θ l ∧ θ l ≤ π-θs
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  have pp := pi_pos
  have hωω (j l : Fin N) : 0 ≤ ω j*ω l := mul_nonneg (hω j) (hω l)
  -- on `E`: `t ≥ 1`, `m ≥ θ_*N/π`
  have mE (j l : Fin N) (e : E j l) : θs*N/π ≤ min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*N-(j:ℕ)-(l:ℕ)) := by
    obtain ⟨_,a1,a2,a3,a4⟩ := e
    have j1 : θs*N/π ≤ ((j:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ pp]; have := up j; rw [le_div_iff₀ Np] at this; nlinarith
    have l1 : θs*N/π ≤ ((l:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ pp]; have := up l; rw [le_div_iff₀ Np] at this; nlinarith
    have j2 : θs*N/π ≤ 2*((N:ℝ)-(j:ℕ)) := by
      rw [div_le_iff₀ pp]; have := upπ j; rw [le_div_iff₀ Np] at this; nlinarith
    have l2 : θs*N/π ≤ 2*((N:ℝ)-(l:ℕ)) := by
      rw [div_le_iff₀ pp]; have := upπ l; rw [le_div_iff₀ Np] at this; nlinarith
    have q : 0 ≤ θs*N/π := by positivity
    refine le_min (by linarith) (by linarith)
  have tE (j l : Fin N) (e : E j l) : 1 ≤ |((j:ℕ):ℝ)-(l:ℕ)| := by
    have ne : (j:ℕ) ≠ (l:ℕ) := by
      intro h; exact e.1 (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · have : ((j:ℕ):ℝ)+1 ≤ (l:ℕ) := by exact_mod_cast h
      rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      linarith
    · have : ((l:ℕ):ℝ)+1 ≤ (j:ℕ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  set g : Fin N → Fin N → ℝ := fun j l => c*θs/(π*N)*|((j:ℕ):ℝ)-(l:ℕ)|
  have gle (j l : Fin N) (e : E j l) : g j l ≤ |ω j-ω l| := by
    refine le_trans ?_ (gapc j l)
    have m := mE j l e
    have t0 : 0 ≤ |((j:ℕ):ℝ)-(l:ℕ)| := abs_nonneg _
    have : c*θs/(π*N)*|((j:ℕ):ℝ)-(l:ℕ)|=c*(|((j:ℕ):ℝ)-(l:ℕ)| *(θs*N/π))/(N:ℝ)^2 := by
      field_simp
    simp only [g]; rw [this]
    gcongr
  have gpos (j l : Fin N) (e : E j l) : 0<g j l := by
    have := tE j l e; simp only [g]; positivity
  constructor
  · -- `K_0^{-1}E`
    have G0 : 0<c*θs/(π*N) := by positivity
    have := K0_inverse hωω G0 (fun j l e => le_trans (by
        have := tE j l e
        have : c*θs/(π*N)*1 ≤ g j l := by simp only [g]; gcongr
        linarith) (gle j l e)) (E:=E) hY
    have e : (π*N/(c*θs))^2=1/(c*θs/(π*N))^2 := by field_simp
    rw [e,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    linarith
  · -- `B_0K_0^{-1}E`
    refine B0_bound hωω gpos gle φ (fun l => ?_) hY
    calc (∑ j ∈ univ.filter (fun j => E j l),(∑ c,φ c j^2)/g j l^2)
        ≤ ∑ j ∈ univ.filter (fun j => E j l),(A^2/N)*((π*N/(c*θs))^2*(1/(((j:ℕ):ℝ)-(l:ℕ))^2)) := by
          refine sum_le_sum fun j hj => ?_
          have e := (mem_filter.mp hj).2
          have gp := gpos j l e
          have eg : (A^2/N)*((π*N/(c*θs))^2*(1/(((j:ℕ):ℝ)-(l:ℕ))^2))=(A^2/N)/g j l^2 := by
            simp only [g]; rw [mul_pow,sq_abs]; field_simp
          rw [eg]; gcongr; exact amp j
      _ ≤ ∑ j : Fin N,(A^2/N)*((π*N/(c*θs))^2*(if j ≠ l then 1/(((j:ℕ):ℝ)-(l:ℕ))^2 else 0)) := by
          rw [sum_filter]
          refine sum_le_sum fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; push Not at h2; subst h2
            exact h1.1 rfl
          · positivity
          · positivity
      _ = (A^2/N)*(π*N/(c*θs))^2*∑ j : Fin N,(if j ≠ l then 1/(((j:ℕ):ℝ)-(l:ℕ))^2 else 0) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ (A^2/N)*(π*N/(c*θs))^2*4 := by gcongr; exact off_inv_sq_sum l
      _ = 4*A^2*π^2*N/(c*θs)^2 := by field_simp

end
end SlabHeat3D
