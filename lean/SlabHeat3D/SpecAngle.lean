import SlabHeat3D.SpecWeighted

/-! # M3, Lemma st-spec: `b_c`, `b_s` are bounded and Lipschitz in the angle

The weighted norm `‖y‖_w=max_i|y_i|/(1+i)` of the paper, the fixed-point
equation `y=u+εD_θy`, and the conclusions used for the counting:
`b_c`, `b_s` bounded and Lipschitz in `θ`, `b_s(0)=0`, `b_c(π)=0`,
`b_c(0)=Σ_{k,j}W^L_{kj}(0)+O(ε)`.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

variable {N : ℕ}

/-! ### The weighted norm -/

/-- `y_i/(1+i)`. -/
def wv (y : Fin N → ℝ) : Fin N → ℝ := fun i => y i/(((i:ℕ):ℝ)+1)
/-- `max_i|y_i|/(1+i)`. -/
def wn (y : Fin N → ℝ) : ℝ := ‖wv y‖

theorem wn_nonneg (y : Fin N → ℝ) : 0 ≤ wn y := norm_nonneg _

theorem abs_le_wn (y : Fin N → ℝ) (i : Fin N) : |y i| ≤ wn y*(((i:ℕ):ℝ)+1) := by
  have h := norm_le_pi_norm (wv y) i
  have p : (0:ℝ)<((i:ℕ):ℝ)+1 := by positivity
  simp only [wv,Real.norm_eq_abs,abs_div,abs_of_pos p] at h
  rw [div_le_iff₀ p] at h
  exact h

theorem wn_le {y : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i,|y i| ≤ M*(((i:ℕ):ℝ)+1)) : wn y ≤ M := by
  unfold wn
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_
  have p : (0:ℝ)<((i:ℕ):ℝ)+1 := by positivity
  simp only [wv,Real.norm_eq_abs,abs_div,abs_of_pos p]
  rw [div_le_iff₀ p]; exact h i

theorem wn_add (y z : Fin N → ℝ) : wn (y+z) ≤ wn y+wn z := by
  unfold wn
  have : wv (y+z)=wv y+wv z := by funext i; simp [wv,add_div]
  rw [this]; exact norm_add_le _ _

theorem wn_smul (c : ℝ) (y : Fin N → ℝ) : wn (c • y)=|c| *wn y := by
  unfold wn
  have : wv (c • y)=c • wv y := by funext i; simp [wv,mul_div_assoc]
  rw [this,norm_smul,Real.norm_eq_abs]

theorem eq_zero_of_wn {y : Fin N → ℝ} (h : wn y=0) : y=0 := by
  unfold wn at h
  rw [norm_eq_zero] at h
  funext i
  have := congrFun h i
  have p : (0:ℝ)<((i:ℕ):ℝ)+1 := by positivity
  simp only [wv,Pi.zero_apply,div_eq_zero_iff] at this
  rcases this with h|h
  · exact h
  · linarith

theorem succ_le_wf (i j : Fin N) : (((j:ℕ):ℝ)+1) ≤ (((i:ℕ):ℝ)+1)*wf ((i:ℕ):ℤ) j := by
  unfold wf
  push_cast
  have a := le_abs_self (((i:ℕ):ℝ)-((j:ℕ):ℝ))
  have b := neg_abs_le (((i:ℕ):ℝ)-((j:ℕ):ℝ))
  have i0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
  have c0 : 0 ≤ |((i:ℕ):ℝ)-((j:ℕ):ℝ)| := abs_nonneg _
  nlinarith

/-- `‖Ay‖_w ≤ K‖y‖_w` when `Σ_j|A_{ij}|(1+|i-j|) ≤ K`. -/
theorem wn_mulVec (A : Matrix (Fin N) (Fin N) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i : Fin N,(∑ j,|A i j| *wf ((i:ℕ):ℤ) j) ≤ K) (y : Fin N → ℝ) :
    wn (A *ᵥ y) ≤ K*wn y := by
  refine wn_le (by have := wn_nonneg y; positivity) fun i => ?_
  have p : (0:ℝ) ≤ ((i:ℕ):ℝ)+1 := by positivity
  calc |(A *ᵥ y) i| ≤ ∑ j,|A i j| *|y j| := by
        simp only [Matrix.mulVec,dotProduct]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply sum_congr rfl; intro j _; rw [abs_mul]
    _ ≤ ∑ j,|A i j| *(wn y*((((i:ℕ):ℝ)+1)*wf ((i:ℕ):ℤ) j)) := by
        apply sum_le_sum; intro j _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_le_wn y j).trans (mul_le_mul_of_nonneg_left (succ_le_wf i j) (wn_nonneg y))
    _ = wn y*(((i:ℕ):ℝ)+1)*∑ j,|A i j| *wf ((i:ℕ):ℤ) j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ wn y*(((i:ℕ):ℝ)+1)*K := by
        apply mul_le_mul_of_nonneg_left (hA i); have := wn_nonneg y; positivity
    _ = K*wn y*(((i:ℕ):ℝ)+1) := by ring

/-! ### Fixed points in the weighted norm -/

theorem wn_fix {A : Matrix (Fin N) (Fin N) ℝ} {K ε : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i : Fin N,(∑ j,|A i j| *wf ((i:ℕ):ℤ) j) ≤ K) (hq : |ε| *K ≤ 1/2)
    {y v : Fin N → ℝ} (hy : y=v+ε • (A *ᵥ y)) : wn y ≤ 2*wn v := by
  have h1 : wn y ≤ wn v+|ε| *(K*wn y) := by
    calc wn y=wn (v+ε • (A *ᵥ y)) := by rw [← hy]
      _ ≤ wn v+wn (ε • (A *ᵥ y)) := wn_add _ _
      _ ≤ wn v+|ε| *(K*wn y) := by
          rw [wn_smul]; gcongr; exact wn_mulVec A hK hA y
  have := wn_nonneg y
  nlinarith

theorem wn_fix_diff {A A' : Matrix (Fin N) (Fin N) ℝ} {K L ε : ℝ} (hK : 0 ≤ K) (L0 : 0 ≤ L)
    (hA : ∀ i : Fin N,(∑ j,|A i j| *wf ((i:ℕ):ℤ) j) ≤ K)
    (hAA : ∀ i : Fin N,(∑ j,|A i j-A' i j| *wf ((i:ℕ):ℤ) j) ≤ L) (hq : |ε| *K ≤ 1/2)
    {y v y' v' : Fin N → ℝ} (hy : y=v+ε • (A *ᵥ y)) (hy' : y'=v'+ε • (A' *ᵥ y')) :
    wn (y-y') ≤ 2*(wn (v-v')+|ε| *(L*wn y')) := by
  have e : y-y'=(v-v')+ε • (A *ᵥ (y-y'))+ε • ((A-A') *ᵥ y') := by
    rw [Matrix.mulVec_sub,Matrix.sub_mulVec,smul_sub,smul_sub]
    conv_lhs => rw [hy,hy']
    abel
  have hAA' : ∀ i : Fin N,(∑ j,|(A-A') i j| *wf ((i:ℕ):ℤ) j) ≤ L := fun i => by
    simpa only [Matrix.sub_apply] using hAA i
  have h1 : wn (y-y') ≤ wn (v-v')+|ε| *(K*wn (y-y'))+|ε| *(L*wn y') := by
    calc wn (y-y')=wn ((v-v')+ε • (A *ᵥ (y-y'))+ε • ((A-A') *ᵥ y')) := by rw [← e]
      _ ≤ wn ((v-v')+ε • (A *ᵥ (y-y')))+wn (ε • ((A-A') *ᵥ y')) := wn_add _ _
      _ ≤ (wn (v-v')+wn (ε • (A *ᵥ (y-y'))))+wn (ε • ((A-A') *ᵥ y')) := by
          gcongr; exact wn_add _ _
      _ ≤ wn (v-v')+|ε| *(K*wn (y-y'))+|ε| *(L*wn y') := by
          rw [wn_smul,wn_smul]
          gcongr
          · exact wn_mulVec A hK hA _
          · exact wn_mulVec (A-A') L0 hAA' _
  have := wn_nonneg (y-y')
  have := wn_nonneg y'
  nlinarith [abs_nonneg ε]

/-! ### The slab solution and the end coefficient -/

variable {s C : ℝ}

theorem matrix_wsum (θ : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) (i : Fin N) :
    (∑ j,|duhamelMatrix θ W (mirrorMat W) i j| * wf ((i:ℕ):ℤ) j) ≤ rowConst s C :=
  row_wsum θ hs hC hW (by omega) (by have := i.isLt; omega)

theorem matrix_wlip (θ θ' : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hWW : ∀ k j,|W k j-W' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|) (i : Fin N) :
    (∑ j,|duhamelMatrix θ W (mirrorMat W) i j-duhamelMatrix θ' W' (mirrorMat W') i j| * wf ((i:ℕ):ℤ) j) ≤
      lipConst s C*|θ-θ'| :=
  row_wlip θ θ' hs hC hW hWW (by omega) (by have := i.isLt; omega)

/-- `1-εD_θ` is invertible when `|ε|K ≤ 1/2`, and the slab solution is the fixed point. -/
theorem slabSolve_fix (θ ε : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) (hq : |ε| * rowConst s C ≤ 1/2)
    (u : ℤ → ℝ) :
    slabSolve θ ε W (mirrorMat W) u=slabVec N u+ε • (duhamelMatrix θ W (mirrorMat W) *ᵥ
      slabSolve θ ε W (mirrorMat W) u) := by
  set T := duhamelMatrix θ W (mirrorMat W)
  have hK := rowConst_nonneg (s:=s) hC
  have unit : IsUnit (1-ε • T) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    have hd : (1-ε • T) *ᵥ (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have fix : a-b=0+ε • (T *ᵥ (a-b)) := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,sub_eq_zero] at hd
      rw [zero_add]; exact hd
    have h := wn_fix hK (matrix_wsum θ hs hC hW) hq fix
    have z : wn (0 : Fin N → ℝ)=0 := by
      unfold wn
      have : wv (0 : Fin N → ℝ)=0 := funext fun i => by simp [wv]
      rw [this,norm_zero]
    rw [z,mul_zero] at h
    exact sub_eq_zero.mp (eq_zero_of_wn (le_antisymm h (wn_nonneg _)))
  have h1 : (1-ε • T) *ᵥ slabSolve θ ε W (mirrorMat W) u=slabVec N u := by
    unfold slabSolve
    rw [Matrix.mulVec_mulVec,Ring.mul_inverse_cancel _ unit,Matrix.one_mulVec]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at h1
  rw [← h1]; abel

theorem pair_bound {K : ℝ} (r1 r0 : Fin N → ℝ) (B1 : (∑ j,|r1 j| * wf (-1) j) ≤ K)
    (B0 : (∑ j,|r0 j| * wf 0 j) ≤ K) (y : Fin N → ℝ) :
    |∑ j,(r1 j-r0 j)*y j| ≤ 2*K*wn y := by
  have w1 (j : Fin N) : (((j:ℕ):ℝ)+1) ≤ wf (-1) j := by
    unfold wf; push_cast
    have := le_abs_self ((-1:ℝ)-((j:ℕ):ℝ)); have := neg_abs_le ((-1:ℝ)-((j:ℕ):ℝ)); linarith
  have w0 (j : Fin N) : (((j:ℕ):ℝ)+1) ≤ wf 0 j := by
    unfold wf; push_cast
    have := neg_abs_le ((0:ℝ)-((j:ℕ):ℝ)); linarith
  have wn0 := wn_nonneg y
  calc |∑ j,(r1 j-r0 j)*y j| ≤ ∑ j,(|r1 j|+|r0 j|)*|y j| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]; gcongr; exact abs_sub _ _
    _ ≤ ∑ j,(|r1 j| * wf (-1) j+|r0 j| * wf 0 j)*wn y := by
        apply sum_le_sum; intro j _
        have a := abs_le_wn y j
        calc (|r1 j|+|r0 j|)*|y j| ≤ (|r1 j|+|r0 j|)*(wn y*(((j:ℕ):ℝ)+1)) := by gcongr
          _ = (|r1 j| *(((j:ℕ):ℝ)+1)+|r0 j| *(((j:ℕ):ℝ)+1))*wn y := by ring
          _ ≤ _ := by gcongr <;> [exact w1 j; exact w0 j]
    _ = ((∑ j,|r1 j| * wf (-1) j)+∑ j,|r0 j| * wf 0 j)*wn y := by rw [← sum_add_distrib,sum_mul]
    _ ≤ (K+K)*wn y := by gcongr
    _ = 2*K*wn y := by ring

/-- **`b` is bounded and Lipschitz in the angle.** For an input family with
`‖u(θ)‖_w ≤ 1` and `‖u(θ)-u(θ')‖_w ≤ |θ-θ'|`, the end coefficient
`b(θ)=(D_θy)_{-1}-(D_θy)_0` satisfies `|b| ≤ 4K` and is Lipschitz with a
constant depending only on `C`, `s` and `|ε|`. -/
theorem endB_angle (hs : 0<s) (hC : 0 ≤ C) (ε : ℝ) (WL : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hL : ∀ θ k j,|WL θ k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hLip : ∀ θ θ' k j,|WL θ k j-WL θ' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    (hq : |ε| * rowConst s C ≤ 1/2) (u : ℝ → ℤ → ℝ)
    (hu1 : ∀ θ,wn (slabVec N (u θ)) ≤ 1)
    (hu2 : ∀ θ θ',wn (slabVec N (u θ)-slabVec N (u θ')) ≤ |θ-θ'|) :
    (∀ θ,|endB θ ε (WL θ) (mirrorMat (WL θ)) (u θ)| ≤ 4*rowConst s C) ∧
    ∀ θ θ',|endB θ ε (WL θ) (mirrorMat (WL θ)) (u θ)-endB θ' ε (WL θ') (mirrorMat (WL θ')) (u θ')| ≤
      (4*lipConst s C+4*rowConst s C*(1+2*|ε| * lipConst s C))*|θ-θ'| := by
  set K := rowConst s C
  set L := lipConst s C
  have hK : 0 ≤ K := rowConst_nonneg hC
  have hL0 : 0 ≤ L := lipConst_nonneg hC
  have ywn (θ : ℝ) : wn (slabSolve θ ε (WL θ) (mirrorMat (WL θ)) (u θ)) ≤ 2 := by
    have := wn_fix hK (matrix_wsum θ hs hC (hL θ)) hq (slabSolve_fix θ ε hs hC (hL θ) hq (u θ))
    have := hu1 θ; linarith
  have rb (θ : ℝ) (i : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ N) :
      (∑ j,|duhamelRow θ (WL θ) (mirrorMat (WL θ)) i j| * wf i j) ≤ K :=
    row_wsum θ hs hC (hL θ) h1 h2
  refine ⟨fun θ => ?_,fun θ θ' => ?_⟩
  · unfold endB
    refine (pair_bound _ _ (rb θ (-1) le_rfl (by omega)) (rb θ 0 (by omega) (by omega)) _).trans ?_
    have := ywn θ; nlinarith
  · set y := slabSolve θ ε (WL θ) (mirrorMat (WL θ)) (u θ)
    set y' := slabSolve θ' ε (WL θ') (mirrorMat (WL θ')) (u θ')
    have hd := wn_fix_diff hK (by positivity : 0 ≤ L*|θ-θ'|) (matrix_wsum θ hs hC (hL θ))
      (matrix_wlip θ θ' hs hC (hL θ) (hLip θ θ')) hq
      (slabSolve_fix θ ε hs hC (hL θ) hq (u θ)) (slabSolve_fix θ' ε hs hC (hL θ') hq (u θ'))
    have hdy : wn (y-y') ≤ 2*(|θ-θ'|+|ε| *(L*|θ-θ'| *2)) := by
      refine hd.trans ?_
      have := hu2 θ θ'
      have := ywn θ'
      have : |ε| *(L*|θ-θ'| * wn y') ≤ |ε| *(L*|θ-θ'| *2) := by gcongr
      linarith
    set R := fun (t : ℝ) (i : ℤ) (j : Fin N) => duhamelRow t (WL t) (mirrorMat (WL t)) i j
    have split : endB θ ε (WL θ) (mirrorMat (WL θ)) (u θ)-endB θ' ε (WL θ') (mirrorMat (WL θ')) (u θ')=
        (∑ j,((R θ (-1) j-R θ' (-1) j)-(R θ 0 j-R θ' 0 j))*y j)+
          ∑ j,(R θ' (-1) j-R θ' 0 j)*(y-y') j := by
      unfold endB
      rw [← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl; intro j _
      simp only [R,Pi.sub_apply]; ring
    rw [split]
    have p1 := pair_bound (K:=L*|θ-θ'|) (fun j => R θ (-1) j-R θ' (-1) j) (fun j => R θ 0 j-R θ' 0 j)
      (row_wlip θ θ' hs hC (hL θ) (hLip θ θ') le_rfl (by omega))
      (row_wlip θ θ' hs hC (hL θ) (hLip θ θ') (by omega) (by omega)) y
    have p2 := pair_bound (fun j => R θ' (-1) j) (fun j => R θ' 0 j)
      (rb θ' (-1) le_rfl (by omega)) (rb θ' 0 (by omega) (by omega)) (y-y')
    have yb : wn y ≤ 2 := ywn θ
    have e0 : 0 ≤ |θ-θ'| := abs_nonneg _
    have t1 : 2*(L*|θ-θ'|)*wn y ≤ 4*L*|θ-θ'| := by
      have := mul_le_mul_of_nonneg_left yb (by positivity : (0:ℝ) ≤ 2*(L*|θ-θ'|)); linarith
    have t2 : 2*K*wn (y-y') ≤ 4*K*(1+2*|ε| *L)*|θ-θ'| := by
      have := mul_le_mul_of_nonneg_left hdy (by positivity : (0:ℝ) ≤ 2*K)
      nlinarith
    calc _ ≤ |∑ j,((R θ (-1) j-R θ' (-1) j)-(R θ 0 j-R θ' 0 j))*y j|+
          |∑ j,(R θ' (-1) j-R θ' 0 j)*(y-y') j| := abs_add_le _ _
      _ ≤ 2*(L*|θ-θ'|)*wn y+2*K*wn (y-y') := add_le_add p1 p2
      _ ≤ _ := by nlinarith

/-! ### The inputs and the values at `θ=0`, `θ=π` -/

theorem cosInput_wn (θ : ℝ) : wn (slabVec N (cosInput θ)) ≤ 1 :=
  wn_le zero_le_one fun i => by
    simp only [slabVec,cosInput,one_mul]
    exact (Real.abs_cos_le_one _).trans (by have : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _; linarith)

theorem sinInput_wn (θ : ℝ) : wn (slabVec N (sinInput θ)) ≤ 1 :=
  wn_le zero_le_one fun i => by
    simp only [slabVec,sinInput,one_mul]
    exact (Real.abs_sin_le_one _).trans (by have : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _; linarith)

theorem cosInput_wlip (θ θ' : ℝ) :
    wn (slabVec N (cosInput θ)-slabVec N (cosInput θ')) ≤ |θ-θ'| :=
  wn_le (abs_nonneg _) fun i => by
    simp only [Pi.sub_apply,slabVec,cosInput]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub,abs_mul]
    have : |((((i:ℕ):ℤ):ℝ)+1/2)| ≤ ((i:ℕ):ℝ)+1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]; linarith
    nlinarith [abs_nonneg (θ-θ')]

theorem sinInput_wlip (θ θ' : ℝ) :
    wn (slabVec N (sinInput θ)-slabVec N (sinInput θ')) ≤ |θ-θ'| :=
  wn_le (abs_nonneg _) fun i => by
    simp only [Pi.sub_apply,slabVec,sinInput]
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub,abs_mul]
    have : |((((i:ℕ):ℤ):ℝ)+1/2)| ≤ ((i:ℕ):ℝ)+1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]; linarith
    nlinarith [abs_nonneg (θ-θ')]

theorem endB_zero_input (θ ε : ℝ) (W W' : Matrix (Fin N) (Fin N) ℝ) {u : ℤ → ℝ} (hu : ∀ i,u i=0) :
    endB θ ε W W' u=0 := by
  have : slabVec N u=0 := funext fun j => by simp [slabVec,hu]
  simp [endB,slabSolve,this]

/-- `b_s(0)=0`. -/
theorem endB_sin_zero (ε : ℝ) (W W' : Matrix (Fin N) (Fin N) ℝ) : endB 0 ε W W' (sinInput 0)=0 :=
  endB_zero_input 0 ε W W' fun i => by simp [sinInput]

/-- `b_c(π)=0`. -/
theorem endB_cos_pi (ε : ℝ) (W W' : Matrix (Fin N) (Fin N) ℝ) : endB Real.pi ε W W' (cosInput Real.pi)=0 :=
  endB_zero_input _ ε W W' fun i => by
    unfold cosInput
    rw [Real.cos_eq_zero_iff]
    exact ⟨i,by ring⟩

theorem sineSum_at_zero (m : ℕ) : sineSum 0 m=m := by simp [sineSum]

/-- At `θ=0` the two left rows differ by the column sums of `W^L`. -/
theorem rows_at_zero (W : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    duhamelRow 0 W (mirrorMat W) (-1) j-duhamelRow 0 W (mirrorMat W) 0 j=∑ k,W k j := by
  rw [duhamelRow_split,duhamelRow_split]
  have z1 : leftPart 0 W ((N:ℤ)-1-(-1)) (Fin.rev j)=0 := by
    unfold leftPart; apply sum_eq_zero; intro k _
    unfold leftKernel; rw [if_neg (by have := k.isLt; omega)]; ring
  have z0 : leftPart 0 W ((N:ℤ)-1-0) (Fin.rev j)=0 := by
    unfold leftPart; apply sum_eq_zero; intro k _
    unfold leftKernel; rw [if_neg (by have := k.isLt; omega)]; ring
  rw [z1,z0,add_zero,add_zero]
  unfold leftPart
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro k _
  unfold leftKernel sineKernel
  rw [if_pos (by omega)]
  rw [sineSum_at_zero]
  by_cases c : (0:ℤ)<((k:ℕ):ℤ)
  · rw [if_pos c,sineSum_at_zero]
    have a : ((((k:ℕ):ℤ)-(-1)).toNat:ℝ)=((k:ℕ):ℝ)+1 := by
      have : (((k:ℕ):ℤ)-(-1)).toNat=(k:ℕ)+1 := by omega
      rw [this]; push_cast; ring
    have b : ((((k:ℕ):ℤ)-0).toNat:ℝ)=((k:ℕ):ℝ) := by
      have : (((k:ℕ):ℤ)-0).toNat=(k:ℕ) := by omega
      rw [this]
    rw [a,b]; ring
  · rw [if_neg c]
    have : (k:ℕ)=0 := by omega
    have a : ((((k:ℕ):ℤ)-(-1)).toNat:ℝ)=1 := by
      have : (((k:ℕ):ℤ)-(-1)).toNat=1 := by omega
      rw [this]; norm_num
    rw [a]; ring

/-- `b_c(0)=Σ_{k,j}W^L_{kj}(0)+O(ε)`: `|b_c(0)-ΣW^L(0)| ≤ 4|ε|K²`. -/
theorem endB_cos_zero (hs : 0<s) (hC : 0 ≤ C) (ε : ℝ) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) (hq : |ε| * rowConst s C ≤ 1/2) :
    |endB 0 ε W (mirrorMat W) (cosInput 0)-∑ j,∑ k,W k j| ≤ 4*|ε| * rowConst s C^2 := by
  set K := rowConst s C
  have hK : 0 ≤ K := rowConst_nonneg hC
  set y := slabSolve 0 ε W (mirrorMat W) (cosInput 0)
  set e1 : Fin N → ℝ := fun _ => 1 with he1
  have fix := slabSolve_fix 0 ε hs hC hW hq (cosInput 0)
  have one : slabVec N (cosInput 0)=e1 := funext fun j => by simp [slabVec,cosInput,e1]
  have yb : wn y ≤ 2 := by
    have := wn_fix hK (matrix_wsum 0 hs hC hW) hq fix
    have := cosInput_wn (N:=N) 0; linarith
  have dev : wn (y-e1) ≤ |ε| *(K*2) := by
    have e : y-e1=ε • (duhamelMatrix 0 W (mirrorMat W) *ᵥ y) := by
      rw [sub_eq_iff_eq_add',← one]; exact fix
    rw [e,wn_smul]
    gcongr
    exact (wn_mulVec _ hK (matrix_wsum 0 hs hC hW) y).trans (by nlinarith)
  have split : endB 0 ε W (mirrorMat W) (cosInput 0)-∑ j,∑ k,W k j=
      ∑ j,(duhamelRow 0 W (mirrorMat W) (-1) j-duhamelRow 0 W (mirrorMat W) 0 j)*(y-e1) j := by
    unfold endB
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    rw [← rows_at_zero W j]
    simp only [Pi.sub_apply,e1]; ring
  rw [split]
  refine (pair_bound _ _ (row_wsum 0 hs hC hW le_rfl (by omega))
    (row_wsum 0 hs hC hW (by omega) (by omega)) _).trans ?_
  have := abs_nonneg ε
  have : 2*rowConst s C*wn (y-e1) ≤ 2*K*(|ε| *(K*2)) := mul_le_mul_of_nonneg_left dev (by positivity)
  nlinarith

end
end SlabHeat3D
