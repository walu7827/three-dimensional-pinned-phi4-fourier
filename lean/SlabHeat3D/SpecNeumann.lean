import SlabHeat3D.SpecRecursion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # M3, Lemma st-spec: the sine kernel is uniformly bounded; Neumann series

Paper (proof of Lemma st-spec): "Since `|s_m| ≤ m` …, the exponential
weights make `D_θ` … uniformly bounded in the maximum norm. … solve
`y=u+εD_θy` in the slab by a Neumann series and define the two outer values
by the same formula."

Inputs: `|W^L_{kj}| ≤ Ce^{-s(k+j)}` and `|W^R_{kj}| ≤ Ce^{-s(2n-k-j)}`,
`n=N-1` (the end-bound splitting of `W_θ`). The bound on `D_θ` depends only
on `C` and `s`: not on `N` and not on `θ`.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

/-- `|sin(mθ)| ≤ m|sin θ|`, hence `|s_m(θ)| ≤ m`. -/
theorem abs_sin_nat_mul_le (θ : ℝ) (m : ℕ) : |Real.sin (m*θ)| ≤ m*|Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul,one_mul,Real.sin_add]
    calc |Real.sin (m*θ)*Real.cos θ+Real.cos (m*θ)*Real.sin θ|
        ≤ |Real.sin (m*θ)| *|Real.cos θ|+|Real.cos (m*θ)| *|Real.sin θ| := by
          rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
      _ ≤ |Real.sin (m*θ)| *1+1*|Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (m+1)*|Real.sin θ| := by linarith

theorem sineSum_abs_le (θ : ℝ) (m : ℕ) : |sineSum θ m| ≤ m := by
  unfold sineSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ k ∈ range m,|Real.cos (((m:ℝ)-1-2*k)*θ)|) ≤ ∑ k ∈ range m,(1:ℝ) :=
        sum_le_sum fun k _ => Real.abs_cos_le_one _
    _ = m := by simp

theorem sineKernel_abs_le (θ : ℝ) (m : ℕ) : |sineKernel θ m| ≤ m := by
  simpa [sineKernel] using sineSum_abs_le θ m

theorem sineKernel_abs_le_int (θ : ℝ) {m : ℤ} (hm : 0 ≤ m) : |sineKernel θ m| ≤ m := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hm
  exact_mod_cast sineKernel_abs_le θ k

theorem leftKernel_abs (θ : ℝ) {i : ℤ} (hi : -1 ≤ i) (k : ℕ) : |leftKernel θ k i| ≤ k+1 := by
  unfold leftKernel
  split_ifs with c
  · have := sineKernel_abs_le_int θ (m:=k-i) (by omega)
    have e : ((k-i:ℤ):ℝ) ≤ (k:ℝ)+1 := by
      have : k-i ≤ (k:ℤ)+1 := by omega
      exact_mod_cast this
    linarith
  · simp; positivity

theorem rightKernel_abs (θ : ℝ) {N : ℕ} {i : ℤ} (hi : i ≤ N) (k : Fin N) :
    |rightKernel θ k i| ≤ (N-1-(k:ℕ) : ℕ)+1 := by
  unfold rightKernel
  have hk := k.isLt
  split_ifs with c
  · have := sineKernel_abs_le_int θ (m:=i-k) (by omega)
    have e : ((i-k:ℤ):ℝ) ≤ ((N-1-(k:ℕ) : ℕ):ℝ)+1 := by
      have : i-k ≤ ((N-1-(k:ℕ) : ℕ):ℤ)+1 := by omega
      exact_mod_cast this
    linarith
  · simp; positivity

/-- The row of `D_θ` at the layer `i` (also at the outer values `-1`, `N`). -/
def duhamelRow (θ : ℝ) {N : ℕ} (WL WR : Matrix (Fin N) (Fin N) ℝ) (i : ℤ) (j : Fin N) : ℝ :=
  ∑ k : Fin N,(leftKernel θ k i*WL k j+rightKernel θ k i*WR k j)

/-- `D_θ` restricted to the slab, as a matrix. -/
def duhamelMatrix (θ : ℝ) {N : ℕ} (WL WR : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => duhamelRow θ WL WR (i:ℕ) j

/-- The slab input `Wy` extended by zero. -/
def slabInput {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < N then (W *ᵥ y) ⟨k,hk⟩ else 0

theorem duhamel_eq_row (θ : ℝ) {N : ℕ} (WL WR : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (i : ℤ) :
    duhamel θ N (slabInput WL y) (slabInput WR y) i=∑ j,duhamelRow θ WL WR i j*y j := by
  unfold duhamel
  rw [← Fin.sum_univ_eq_sum_range (fun k => leftKernel θ k i*slabInput WL y k+
    rightKernel θ k i*slabInput WR y k) N]
  simp only [slabInput,Fin.is_lt,dif_pos,Fin.eta,Matrix.mulVec,dotProduct,duhamelRow,mul_sum,sum_mul,
    sum_add_distrib,add_mul]
  congr 1 <;> rw [Finset.sum_comm] <;> apply sum_congr rfl <;> intro j _ <;> apply sum_congr rfl <;> intro k _ <;> ring

/-- The constant of the uniform bound, `2C(Σ(k+1)e^{-sk})(Σe^{-sk})`. -/
def duhamelConst (s C : ℝ) : ℝ :=
  2*C*(∑' k : ℕ,((k:ℝ)+1)*Real.exp (-s)^k)*(∑' k : ℕ,Real.exp (-s)^k)

section bounds
variable {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C)

include hs in
theorem exp_neg_lt_one : Real.exp (-s)<1 := by
  have := Real.add_one_lt_exp (x:=s) (by linarith)
  rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)

include hs in
theorem summable_geom_exp : Summable (fun k : ℕ => Real.exp (-s)^k) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_lt_one hs)

include hs in
theorem summable_lin_geom_exp : Summable (fun k : ℕ => ((k:ℝ)+1)*Real.exp (-s)^k) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=Real.exp (-s))
    (by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact exp_neg_lt_one hs)
  simp only [pow_one] at h1
  simpa [add_mul] using h1.add (summable_geom_exp hs)

include hs in
theorem fin_geom_le (N : ℕ) : (∑ k : Fin N,Real.exp (-s)^(k:ℕ)) ≤ ∑' k : ℕ,Real.exp (-s)^k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-s)^k) N]
  exact (summable_geom_exp hs).sum_le_tsum _ (fun k _ => by positivity)

include hs in
theorem fin_lin_geom_le (N : ℕ) :
    (∑ k : Fin N,((k:ℕ)+1:ℝ)*Real.exp (-s)^(k:ℕ)) ≤ ∑' k : ℕ,((k:ℝ)+1)*Real.exp (-s)^k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ)+1)*Real.exp (-s)^k) N]
  exact (summable_lin_geom_exp hs).sum_le_tsum _ (fun k _ => by positivity)

theorem exp_nat (m : ℕ) : Real.exp (-s*(m:ℝ))=Real.exp (-s)^m := by
  rw [← Real.exp_nat_mul]; ring_nf

include hs hC in
/-- **`D_θ` is uniformly bounded**: every row, including the two outer
rows `i=-1` and `i=N`, has absolute sum at most `duhamelConst s C`. -/
theorem duhamelRow_sum_le (θ : ℝ) {N : ℕ} {WL WR : Matrix (Fin N) (Fin N) ℝ}
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    {i : ℤ} (hi1 : -1 ≤ i) (hi2 : i ≤ N) :
    (∑ j,|duhamelRow θ WL WR i j|) ≤ duhamelConst s C := by
  set r := Real.exp (-s)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have term (k j : Fin N) : |leftKernel θ k i*WL k j+rightKernel θ k i*WR k j| ≤
      C*((((k:ℕ)+1:ℝ)*r^(k:ℕ))*r^(j:ℕ))+
      C*((((Fin.rev k:ℕ)+1:ℝ)*r^(Fin.rev k:ℕ))*r^(Fin.rev j:ℕ)) := by
    have rk : (Fin.rev k:ℕ)=N-1-(k:ℕ) := by rw [Fin.val_rev]; omega
    have rj : (Fin.rev j:ℕ)=N-1-(j:ℕ) := by rw [Fin.val_rev]; omega
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      have a := leftKernel_abs θ hi1 k
      have b := hL k j
      rw [exp_nat,pow_add] at b
      calc |leftKernel θ k i| *|WL k j| ≤ ((k:ℕ)+1)*(C*(r^(k:ℕ)*r^(j:ℕ))) :=
            mul_le_mul a b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [abs_mul]
      have a := rightKernel_abs θ hi2 k
      have b := hR k j
      rw [exp_nat,pow_add,← rk,← rj] at b
      rw [← rk] at a
      calc |rightKernel θ k i| *|WR k j| ≤ ((Fin.rev k:ℕ)+1)*(C*(r^(Fin.rev k:ℕ)*r^(Fin.rev j:ℕ))) :=
            mul_le_mul a b (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have rowb (j : Fin N) : |duhamelRow θ WL WR i j| ≤ ∑ k : Fin N,(C*((((k:ℕ)+1:ℝ)*r^(k:ℕ))*r^(j:ℕ))+
      C*((((Fin.rev k:ℕ)+1:ℝ)*r^(Fin.rev k:ℕ))*r^(Fin.rev j:ℕ))) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => term k j)
  refine (sum_le_sum fun j _ => rowb j).trans ?_
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  have e1 : (∑ k : Fin N,(((Fin.rev k:ℕ)+1:ℝ)*r^(Fin.rev k:ℕ)))=∑ k : Fin N,(((k:ℕ)+1:ℝ)*r^(k:ℕ)) :=
    by simpa [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm (fun k : Fin N => (((k:ℕ)+1:ℝ)*r^(k:ℕ)))
  have e2 : (∑ k : Fin N,r^(Fin.rev k:ℕ))=∑ k : Fin N,r^(k:ℕ) :=
    by simpa [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm (fun k : Fin N => r^(k:ℕ))
  rw [e1,e2]
  have A := fin_lin_geom_le hs N
  have G := fin_geom_le hs N
  have A0 : 0 ≤ ∑ k : Fin N,(((k:ℕ)+1:ℝ)*r^(k:ℕ)) := sum_nonneg fun _ _ => by positivity
  have G0 : 0 ≤ ∑ k : Fin N,r^(k:ℕ) := sum_nonneg fun _ _ => by positivity
  unfold duhamelConst
  have := mul_le_mul A G G0 (A0.trans A)
  nlinarith [mul_le_mul_of_nonneg_left this hC]

end bounds

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

theorem linfty_norm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i,(∑ j,|A i j|) ≤ K) : ‖A‖ ≤ K := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i : Fin N => ∑ j : Fin N,‖A i j‖₊) ≤ (⟨K,hK⟩ : NNReal) :=
    Finset.sup_le fun i _ => by
      rw [← NNReal.coe_le_coe]; push_cast
      simpa [Real.norm_eq_abs] using h i
  exact_mod_cast this

/-- **Neumann series for `y=u+εD_θy` in the slab**, uniformly in `N` and `θ`. -/
theorem duhamel_neumann {s C ε θ : ℝ} (hs : 0<s) (hC : 0 ≤ C) {N : ℕ} {WL WR : Matrix (Fin N) (Fin N) ℝ}
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1) (u : Fin N → ℝ) :
    ∃ y : Fin N → ℝ,y=u+ε • (duhamelMatrix θ WL WR *ᵥ y) ∧
      ‖y-u‖ ≤ |ε| *duhamelConst s C/(1-|ε| *duhamelConst s C)*‖u‖ := by
  set T := duhamelMatrix θ WL WR
  set K := duhamelConst s C
  have K0 : 0 ≤ K := by
    unfold K duhamelConst
    have : 0 ≤ ∑' k : ℕ,((k:ℝ)+1)*Real.exp (-s)^k := tsum_nonneg fun k => by positivity
    have : 0 ≤ ∑' k : ℕ,Real.exp (-s)^k := tsum_nonneg fun k => by positivity
    positivity
  have hT : ‖T‖ ≤ K := linfty_norm_le K0 fun i =>
    duhamelRow_sum_le hs hC θ hL hR (by omega) (by have := i.isLt; omega)
  have hq : ‖ε • T‖<1 := by
    calc ‖ε • T‖ ≤ ‖ε‖*‖T‖ := norm_smul_le _ _
      _ ≤ |ε| *K := by rw [Real.norm_eq_abs]; gcongr
      _ < 1 := hε
  let U := Units.oneSub (ε • T) hq
  let y := U.inv *ᵥ u
  have fix : y-ε • (T *ᵥ y)=u := by
    have h1 : (1-ε • T) *ᵥ y=u := by
      change U.val *ᵥ (U.inv *ᵥ u)=u
      rw [Matrix.mulVec_mulVec,U.val_inv,Matrix.one_mulVec]
    rwa [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at h1
  have eq : y=u+ε • (T *ᵥ y) := by rw [← fix]; abel
  refine ⟨y,eq,?_⟩
  have ty : ‖ε • (T *ᵥ y)‖ ≤ |ε| *K*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    gcongr
    exact (Matrix.linfty_opNorm_mulVec T y).trans (by gcongr)
  have dy : y-u=ε • (T *ᵥ y) := by rw [← fix]; abel
  have q1 : 0<1-|ε| *K := by linarith
  have yb : ‖y‖ ≤ ‖u‖+|ε| *K*‖y‖ := by
    calc ‖y‖=‖u+ε • (T *ᵥ y)‖ := by rw [← eq]
      _ ≤ ‖u‖+‖ε • (T *ᵥ y)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have yb' : ‖y‖ ≤ ‖u‖/(1-|ε| *K) := by
    rw [le_div_iff₀ q1]; nlinarith
  rw [dy]
  calc ‖ε • (T *ᵥ y)‖ ≤ |ε| *K*‖y‖ := ty
    _ ≤ |ε| *K*(‖u‖/(1-|ε| *K)) := by gcongr
    _ = _ := by ring

/-- **The solution on `-1 ≤ i ≤ N`.** Solving in the slab and defining the
two outer values by the same formula gives a sequence with
`y_i=u_i+ε(D_θy)_i` for all `-1 ≤ i ≤ N`, so `sine_reduction` applies, and
`|y_i-u_i| ≤ |ε|K‖y‖` at every such `i`, the outer values included. -/
theorem duhamel_solution {s C ε θ : ℝ} (hs : 0<s) (hC : 0 ≤ C) {N : ℕ} {WL WR : Matrix (Fin N) (Fin N) ℝ}
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1) (u : ℤ → ℝ) :
    ∃ y : ℤ → ℝ,
      (∀ i : ℤ,-1 ≤ i → i ≤ N → y i=u i+ε*duhamel θ N
        (slabInput WL (slabVec N y)) (slabInput WR (slabVec N y)) i) ∧
      ‖slabVec N y-slabVec N u‖ ≤
        |ε| *duhamelConst s C/(1-|ε| *duhamelConst s C)*‖slabVec N u‖ ∧
      (∀ i : ℤ,-1 ≤ i → i ≤ N → |y i-u i| ≤ |ε| *duhamelConst s C*‖slabVec N y‖) := by
  obtain ⟨v,fix,bnd⟩ := duhamel_neumann (θ:=θ) hs hC hL hR hε (slabVec N u)
  let y : ℤ → ℝ := fun i => u i+ε*duhamel θ N (slabInput WL v) (slabInput WR v) i
  have sv : slabVec N y=v := by
    funext j
    have := congrFun fix j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at this
    rw [this]
    simp only [slabVec,y,duhamel_eq_row,Matrix.mulVec,dotProduct,duhamelMatrix]
  refine ⟨y,fun i _ _ => by rw [sv],by rw [sv]; exact bnd,fun i h1 h2 => ?_⟩
  rw [sv]
  simp only [y,add_sub_cancel_left,abs_mul,duhamel_eq_row]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg ε)
  calc |∑ j,duhamelRow θ WL WR i j*v j| ≤ ∑ j,|duhamelRow θ WL WR i j| *‖v‖ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul]; gcongr; exact (Real.norm_eq_abs (v j)).symm.le.trans (norm_le_pi_norm v j))
    _ = (∑ j,|duhamelRow θ WL WR i j|)*‖v‖ := by rw [sum_mul]
    _ ≤ duhamelConst s C*‖v‖ := by gcongr; exact duhamelRow_sum_le hs hC θ hL hR h1 h2

/-- The solution of `y=u+εD_θy` satisfies the inhomogeneous recursion in
the slab and, under the two end conditions, the reduced eigen-equation
`(P-x)y=-εWy`. -/
theorem duhamel_solution_reduction {s C ε θ : ℝ} (hs : 0<s) (hC : 0 ≤ C) {N : ℕ}
    {WL WR : Matrix (Fin N) (Fin N) ℝ}
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1) (u : ℤ → ℝ)
    (hu : ∀ i : ℤ,u (i+1)-2*Real.cos θ*u i+u (i-1)=0) :
    ∃ y : ℤ → ℝ,
      ‖slabVec N y-slabVec N u‖ ≤
        |ε| *duhamelConst s C/(1-|ε| *duhamelConst s C)*‖slabVec N u‖ ∧
      (∀ i : Fin N,y ((i:ℤ)+1)-2*Real.cos θ*y i+y ((i:ℤ)-1)=ε*((WL+WR) *ᵥ slabVec N y) i) ∧
      (y (-1)=y 0 → y N=y ((N:ℤ)-1) →
        (pathMatrix N-(-2*Real.cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ slabVec N y=
          -(ε • ((WL+WR) *ᵥ slabVec N y))) := by
  obtain ⟨y,hy,bnd,_⟩ := duhamel_solution (θ:=θ) hs hC hL hR hε u
  exact ⟨y,bnd,sine_reduction WL WR u y hu hy⟩

end
end SlabHeat3D
