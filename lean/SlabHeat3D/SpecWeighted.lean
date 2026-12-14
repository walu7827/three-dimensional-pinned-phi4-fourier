import SlabHeat3D.SpecMirror
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # M3, Lemma st-spec: the end coefficients `b_c`, `b_s` in the angle

Paper (proof of Lemma st-spec): "`b_c,b_s` … and their first derivatives
are bounded: use the norm `max_i|y_i|/(1+i)` in the slab, in which `D_θ`
and its derivative stay bounded because `(1+j)/(1+i) ≤ 1+|i-j|` is
absorbed by the end weights, and the derivatives of the inputs are bounded;
this avoids paying `N` from the far end." Also `b_s(0)=0`, `b_c(π)=0`, and
`b_c(0)=Σ_{k,j}W^L_{kj}(0)+O(ε)`, "because at zero frequency the difference
of the sine kernels of the two left rows is identically one, the cosine
solution is `1+O(ε)`".

Here the derivative bounds are used in their integrated (Lipschitz) form:
`|W^L_{kj}(θ)-W^L_{kj}(θ')| ≤ Ce^{-s(k+j)}|θ-θ'|`, and `W^R` is the mirror
image of `W^L`. The conclusions are Lipschitz bounds for `b_c`, `b_s`.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

/-! ### The sine kernel is Lipschitz in the angle -/

theorem sineSum_lip (θ θ' : ℝ) (m : ℕ) : |sineSum θ m-sineSum θ' m| ≤ (m:ℝ)^2*|θ-θ'| := by
  unfold sineSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ k ∈ range m,|Real.cos (((m:ℝ)-1-2*k)*θ)-Real.cos (((m:ℝ)-1-2*k)*θ')|)
      ≤ ∑ k ∈ range m,(m:ℝ)*|θ-θ'| := sum_le_sum fun k hk => by
        refine (Real.abs_cos_sub_cos_le _ _).trans ?_
        rw [← mul_sub,abs_mul]
        gcongr
        have hk' : (k:ℝ)+1 ≤ m := by have := mem_range.mp hk; exact_mod_cast this
        have k0 : (0:ℝ) ≤ k := k.cast_nonneg
        rw [abs_le]; constructor <;> linarith
    _ = (m:ℝ)^2*|θ-θ'| := by simp; ring

theorem leftKernel_lip (θ θ' : ℝ) {i : ℤ} (hi : -1 ≤ i) (k : ℕ) :
    |leftKernel θ k i-leftKernel θ' k i| ≤ ((k:ℝ)+1)^2*|θ-θ'| := by
  unfold leftKernel
  split_ifs with c
  · unfold sineKernel
    refine (sineSum_lip θ θ' _).trans ?_
    gcongr
    have : (((k:ℤ)-i).toNat:ℤ) ≤ (k:ℤ)+1 := by omega
    have : ((((k:ℤ)-i).toNat : ℕ):ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast this
    exact this
  · simp; positivity

/-! ### Polynomially weighted geometric sums -/

/-- `Σ_k (k+1)^m e^{-sk}`. -/
def polySum (s : ℝ) (m : ℕ) : ℝ := ∑' k : ℕ,((k:ℝ)+1)^m*Real.exp (-s)^k

section sums
variable {s : ℝ} (hs : 0<s)

include hs in
theorem summable_polySum (m : ℕ) : Summable (fun k : ℕ => ((k:ℝ)+1)^m*Real.exp (-s)^k) := by
  set r := Real.exp (-s)
  have r0 : 0<r := Real.exp_pos _
  have h := summable_pow_mul_geometric_of_norm_lt_one m (r:=r)
    (by rw [Real.norm_eq_abs,abs_of_pos r0]; exact exp_neg_lt_one hs)
  have h1 := ((summable_nat_add_iff 1).mpr h).mul_left r⁻¹
  convert h1 using 1
  funext k; push_cast
  rw [pow_succ]; field_simp

theorem polySum_nonneg (m : ℕ) : 0 ≤ polySum s m := tsum_nonneg fun k => by positivity

include hs in
theorem fin_polySum_le (N m : ℕ) :
    (∑ k : Fin N,(((k:ℕ):ℝ)+1)^m*Real.exp (-s)^(k:ℕ)) ≤ polySum s m := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ)+1)^m*Real.exp (-s)^k) N]
  exact (summable_polySum hs m).sum_le_tsum _ (fun k _ => by positivity)

include hs in
theorem polySum_mono {m m' : ℕ} (h : m ≤ m') : polySum s m ≤ polySum s m' := by
  apply (summable_polySum hs m).tsum_le_tsum _ (summable_polySum hs m')
  intro k
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by have : (0:ℝ) ≤ k := k.cast_nonneg; linarith) h

end sums

/-! ### Rows of `D_θ` as two mirrored left parts -/

variable {N : ℕ}

/-- The mirror image of a layer matrix. -/
def mirrorMat (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun k j => A (Fin.rev k) (Fin.rev j)

/-- The left part of a row, `Σ_{k>i}s_{k-i}W_{kj}`. -/
def leftPart (θ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (i : ℤ) (j : Fin N) : ℝ :=
  ∑ k : Fin N,leftKernel θ ((k:ℕ):ℤ) i*W k j

theorem duhamelRow_split (θ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (i : ℤ) (j : Fin N) :
    duhamelRow θ W (mirrorMat W) i j=leftPart θ W i j+leftPart θ W ((N:ℤ)-1-i) (Fin.rev j) := by
  unfold duhamelRow leftPart
  rw [sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  apply sum_congr rfl; intro k _
  simp only [Fin.revPerm_apply,mirrorMat,Fin.rev_rev]
  have := rightKernel_mirror θ k ((N:ℤ)-1-i)
  rw [show (N:ℤ)-1-((N:ℤ)-1-i)=i by ring] at this
  rw [this]

/-- The weight `1+|i-j|`. -/
def wf (i : ℤ) (j : Fin N) : ℝ := 1+|(i:ℝ)-((j:ℕ):ℝ)|

theorem wf_nonneg (i : ℤ) (j : Fin N) : 0 ≤ wf i j := by unfold wf; positivity

theorem wf_mirror (i : ℤ) (j : Fin N) : wf ((N:ℤ)-1-i) (Fin.rev j)=wf i j := by
  unfold wf
  have hj := j.isLt
  rw [Fin.val_rev]
  have : ((N-((j:ℕ)+1) : ℕ):ℝ)=(N:ℝ)-((j:ℕ)+1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; push_cast
  rw [show (N:ℝ)-1-(i:ℝ)-((N:ℝ)-(((j:ℕ):ℝ)+1))=-((i:ℝ)-((j:ℕ):ℝ)) by ring,abs_neg]

variable {s C : ℝ}

theorem left_term (θ : ℝ) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) {i : ℤ} (hi : -1 ≤ i) (k j : Fin N) :
    |leftKernel θ ((k:ℕ):ℤ) i*W k j| *wf i j ≤
      2*C*((((k:ℕ):ℝ)+1)^2*Real.exp (-s)^(k:ℕ))*((((j:ℕ):ℝ)+1)*Real.exp (-s)^(j:ℕ)) := by
  have w := hW k j
  rw [exp_nat,pow_add] at w
  have r0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  by_cases c : i<((k:ℕ):ℤ)
  · have a := leftKernel_abs θ hi (k:ℕ)
    have hwf : wf i j ≤ 2*(((k:ℕ):ℝ)+1)*(((j:ℕ):ℝ)+1) := by
      unfold wf
      have c' : (i:ℝ) ≤ ((k:ℕ):ℝ)-1 := by
        have : i ≤ ((k:ℕ):ℤ)-1 := by omega
        exact_mod_cast this
      have hi' : (-1:ℝ) ≤ i := by exact_mod_cast hi
      have k0 : (0:ℝ) ≤ ((k:ℕ):ℝ) := Nat.cast_nonneg _
      have j0 : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
      have : |(i:ℝ)-((j:ℕ):ℝ)| ≤ ((k:ℕ):ℝ)+((j:ℕ):ℝ)+1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    rw [abs_mul]
    calc |leftKernel θ ((k:ℕ):ℤ) i| *|W k j| *wf i j
        ≤ (((k:ℕ):ℝ)+1)*(C*(Real.exp (-s)^(k:ℕ)*Real.exp (-s)^(j:ℕ)))*(2*(((k:ℕ):ℝ)+1)*(((j:ℕ):ℝ)+1)) :=
          mul_le_mul (mul_le_mul a w (abs_nonneg _) (by positivity)) hwf (wf_nonneg i j) (by positivity)
      _ = _ := by ring
  · have : leftKernel θ ((k:ℕ):ℤ) i=0 := by unfold leftKernel; rw [if_neg c]
    rw [this,zero_mul,abs_zero,zero_mul]; positivity

theorem left_term_lip (θ θ' : ℝ) (hC : 0 ≤ C) {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hWW : ∀ k j,|W k j-W' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    {i : ℤ} (hi : -1 ≤ i) (k j : Fin N) :
    |leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| *wf i j ≤
      4*C*((((k:ℕ):ℝ)+1)^3*Real.exp (-s)^(k:ℕ))*((((j:ℕ):ℝ)+1)*Real.exp (-s)^(j:ℕ))*|θ-θ'| := by
  have w := hW k j
  have ww := hWW k j
  rw [exp_nat,pow_add] at w ww
  have r0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have k0 : (0:ℝ) ≤ ((k:ℕ):ℝ) := Nat.cast_nonneg _
  by_cases c : i<((k:ℕ):ℤ)
  · have a := leftKernel_abs θ' hi (k:ℕ)
    have l := leftKernel_lip θ θ' hi (k:ℕ)
    have hwf : wf i j ≤ 2*(((k:ℕ):ℝ)+1)*(((j:ℕ):ℝ)+1) := by
      unfold wf
      have c' : (i:ℝ) ≤ ((k:ℕ):ℝ)-1 := by
        have : i ≤ ((k:ℕ):ℤ)-1 := by omega
        exact_mod_cast this
      have hi' : (-1:ℝ) ≤ i := by exact_mod_cast hi
      have j0 : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
      have : |(i:ℝ)-((j:ℕ):ℝ)| ≤ ((k:ℕ):ℝ)+((j:ℕ):ℝ)+1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have split : |leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| ≤
        |leftKernel θ ((k:ℕ):ℤ) i-leftKernel θ' ((k:ℕ):ℤ) i| *|W k j|+
          |leftKernel θ' ((k:ℕ):ℤ) i| *|W k j-W' k j| := by
      rw [← abs_mul,← abs_mul]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    set E := Real.exp (-s)^(k:ℕ)*Real.exp (-s)^(j:ℕ)
    have E0 : 0 ≤ E := by positivity
    have hb : |leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| ≤
        2*(((k:ℕ):ℝ)+1)^2*C*E*|θ-θ'| := by
      refine split.trans ?_
      have t1 : |leftKernel θ ((k:ℕ):ℤ) i-leftKernel θ' ((k:ℕ):ℤ) i| *|W k j| ≤
          ((((k:ℕ):ℝ)+1)^2*|θ-θ'|)*(C*E) := by gcongr
      have t2 : |leftKernel θ' ((k:ℕ):ℤ) i| *|W k j-W' k j| ≤ (((k:ℕ):ℝ)+1)*(C*E*|θ-θ'|) := by gcongr
      have : (((k:ℕ):ℝ)+1) ≤ (((k:ℕ):ℝ)+1)^2 := by nlinarith
      have : 0 ≤ C*E*|θ-θ'| := by positivity
      nlinarith
    calc |leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| *wf i j
        ≤ (2*(((k:ℕ):ℝ)+1)^2*C*E*|θ-θ'|)*(2*(((k:ℕ):ℝ)+1)*(((j:ℕ):ℝ)+1)) :=
          mul_le_mul hb hwf (wf_nonneg i j) (by positivity)
      _ = _ := by simp only [E]; ring
  · have h1 : leftKernel θ ((k:ℕ):ℤ) i=0 := by unfold leftKernel; rw [if_neg c]
    have h2 : leftKernel θ' ((k:ℕ):ℤ) i=0 := by unfold leftKernel; rw [if_neg c]
    rw [h1,h2]; simp; positivity

/-- Product of the two Fin-sums. -/
theorem double_sum_le (hs : 0<s) (hC : 0 ≤ C) (m : ℕ) (f : Fin N → Fin N → ℝ)
    (hf : ∀ k j,f k j ≤ 2*C*((((k:ℕ):ℝ)+1)^m*Real.exp (-s)^(k:ℕ))*((((j:ℕ):ℝ)+1)*Real.exp (-s)^(j:ℕ))) :
    (∑ j,∑ k,f k j) ≤ 2*C*polySum s m*polySum s 1 := by
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => hf k j).trans ?_
  simp only [← sum_mul,← mul_sum]
  have a := fin_polySum_le hs N m
  have b := fin_polySum_le hs N 1
  simp only [pow_one] at b
  have a0 : 0 ≤ ∑ k : Fin N,(((k:ℕ):ℝ)+1)^m*Real.exp (-s)^(k:ℕ) := sum_nonneg fun _ _ => by positivity
  have b0 : 0 ≤ ∑ k : Fin N,(((k:ℕ):ℝ)+1)*Real.exp (-s)^(k:ℕ) := sum_nonneg fun _ _ => by positivity
  have := mul_le_mul a b b0 (polySum_nonneg m)
  calc (2*C*∑ k : Fin N,(((k:ℕ):ℝ)+1)^m*Real.exp (-s)^(k:ℕ))*∑ k : Fin N,(((k:ℕ):ℝ)+1)*Real.exp (-s)^(k:ℕ)
      = 2*C*((∑ k : Fin N,(((k:ℕ):ℝ)+1)^m*Real.exp (-s)^(k:ℕ))*∑ k : Fin N,(((k:ℕ):ℝ)+1)*Real.exp (-s)^(k:ℕ)) := by
        ring
    _ ≤ 2*C*(polySum s m*polySum s 1) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2*C*polySum s m*polySum s 1 := by ring

theorem leftPart_wsum (θ : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) {i : ℤ} (hi : -1 ≤ i) :
    (∑ j,|leftPart θ W i j| *wf i j) ≤ 2*C*polySum s 2*polySum s 1 := by
  have h (j : Fin N) : |leftPart θ W i j| *wf i j ≤ ∑ k : Fin N,|leftKernel θ ((k:ℕ):ℤ) i*W k j| *wf i j := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (wf_nonneg i j)
  exact (sum_le_sum fun j _ => h j).trans
    (double_sum_le hs hC 2 _ fun k j => left_term θ hC hW hi k j)

theorem leftPart_wlip (θ θ' : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hWW : ∀ k j,|W k j-W' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    {i : ℤ} (hi : -1 ≤ i) :
    (∑ j,|leftPart θ W i j-leftPart θ' W' i j| *wf i j) ≤ 4*C*polySum s 3*polySum s 1*|θ-θ'| := by
  have h (j : Fin N) : |leftPart θ W i j-leftPart θ' W' i j| *wf i j ≤
      ∑ k : Fin N,|leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| *wf i j := by
    rw [← sum_mul]
    unfold leftPart
    rw [← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (wf_nonneg i j)
  have hC2 : 0 ≤ 2*C*|θ-θ'| := by positivity
  have := double_sum_le (N:=N) hs hC2 3
    (fun k j => |leftKernel θ ((k:ℕ):ℤ) i*W k j-leftKernel θ' ((k:ℕ):ℤ) i*W' k j| *wf i j)
    (fun k j => (left_term_lip θ θ' hC hW hWW hi k j).trans (le_of_eq (by ring)))
  refine (sum_le_sum fun j _ => h j).trans (this.trans (le_of_eq ?_))
  ring

/-- The constant of the weighted row bound. -/
def rowConst (s C : ℝ) : ℝ := 4*C*polySum s 2*polySum s 1
/-- The constant of the weighted Lipschitz bound. -/
def lipConst (s C : ℝ) : ℝ := 8*C*polySum s 3*polySum s 1

theorem rowConst_nonneg (hC : 0 ≤ C) : 0 ≤ rowConst s C := by
  unfold rowConst; have := polySum_nonneg (s:=s) 2; have := polySum_nonneg (s:=s) 1; positivity
theorem lipConst_nonneg (hC : 0 ≤ C) : 0 ≤ lipConst s C := by
  unfold lipConst; have := polySum_nonneg (s:=s) 3; have := polySum_nonneg (s:=s) 1; positivity

/-- **Weighted row bound**: `Σ_j|(D_θ)_{ij}|(1+|i-j|) ≤ K` for `-1 ≤ i ≤ N`. -/
theorem row_wsum (θ : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) {i : ℤ} (h1 : -1 ≤ i) (h2 : i ≤ N) :
    (∑ j,|duhamelRow θ W (mirrorMat W) i j| *wf i j) ≤ rowConst s C := by
  have a := leftPart_wsum θ hs hC hW h1
  have b := leftPart_wsum θ hs hC hW (i:=(N:ℤ)-1-i) (by omega)
  have b' : (∑ j,|leftPart θ W ((N:ℤ)-1-i) (Fin.rev j)| *wf i j)=
      ∑ j,|leftPart θ W ((N:ℤ)-1-i) j| *wf ((N:ℤ)-1-i) j := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl; intro j _
    simp only [Fin.revPerm_apply,Fin.rev_rev]
    rw [← wf_mirror i (Fin.rev j),Fin.rev_rev]
  calc (∑ j,|duhamelRow θ W (mirrorMat W) i j| *wf i j)
      ≤ ∑ j,(|leftPart θ W i j| *wf i j+|leftPart θ W ((N:ℤ)-1-i) (Fin.rev j)| *wf i j) := by
        apply sum_le_sum; intro j _
        rw [duhamelRow_split,← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wf_nonneg i j)
    _ ≤ rowConst s C := by rw [sum_add_distrib,b']; unfold rowConst; linarith

/-- **Weighted Lipschitz bound** of the rows of `D_θ` in the angle. -/
theorem row_wlip (θ θ' : ℝ) (hs : 0<s) (hC : 0 ≤ C) {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hWW : ∀ k j,|W k j-W' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    {i : ℤ} (h1 : -1 ≤ i) (h2 : i ≤ N) :
    (∑ j,|duhamelRow θ W (mirrorMat W) i j-duhamelRow θ' W' (mirrorMat W') i j| *wf i j) ≤
      lipConst s C*|θ-θ'| := by
  have a := leftPart_wlip θ θ' hs hC hW hWW h1
  have b := leftPart_wlip θ θ' hs hC hW hWW (i:=(N:ℤ)-1-i) (by omega)
  have b' : (∑ j,|leftPart θ W ((N:ℤ)-1-i) (Fin.rev j)-leftPart θ' W' ((N:ℤ)-1-i) (Fin.rev j)| *wf i j)=
      ∑ j,|leftPart θ W ((N:ℤ)-1-i) j-leftPart θ' W' ((N:ℤ)-1-i) j| *wf ((N:ℤ)-1-i) j := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl; intro j _
    simp only [Fin.revPerm_apply,Fin.rev_rev]
    rw [← wf_mirror i (Fin.rev j),Fin.rev_rev]
  calc (∑ j,|duhamelRow θ W (mirrorMat W) i j-duhamelRow θ' W' (mirrorMat W') i j| *wf i j)
      ≤ ∑ j,(|leftPart θ W i j-leftPart θ' W' i j| *wf i j+
          |leftPart θ W ((N:ℤ)-1-i) (Fin.rev j)-leftPart θ' W' ((N:ℤ)-1-i) (Fin.rev j)| *wf i j) := by
        apply sum_le_sum; intro j _
        rw [duhamelRow_split,duhamelRow_split,← add_mul]
        refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (abs_add_le _ _)) (wf_nonneg i j)
        congr 1; ring
    _ ≤ lipConst s C*|θ-θ'| := by rw [sum_add_distrib,b']; unfold lipConst; linarith

end
end SlabHeat3D
