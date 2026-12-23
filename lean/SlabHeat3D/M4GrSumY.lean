import SlabHeat3D.M4Recursion
import SlabHeat3D.M4Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# M4: the first bound of le:gr-sum from the energies of the recursion

growing.tex, proof of le:gr-sum:
> Take the real energy of each `Z_{i,l}`. The input work at the first level is
> controlled by the last line of Lemma le:gr-identities. At higher levels … Lemma
> le:gr-identities gives `nεRe⟨Z_{i,l},𝖱Z_{i-1,l}⟩=b_0Re⟨Z_{i-1,l},(T_ret)Z_{i-1,l}⟩` up to
> negligible errors … Weighting by `4^l`, the work entering from `l-1` is bounded by
> the first line of Lemma le:gr-loc and costs the factor `4^l/4^{l-1}=4`; the rest
> is controlled by Lemma le:gr-loc and the dissipation of `𝖢_j`. Hence
> `Y'≤C(1+(m+1)Y)`, which gives the first bound.

Abstract form over the recursion `recZ`. Inputs, in the paper's order:
dissipation `⟨v,A_iv⟩≤0`; the input work `⟨Z_{0,0},src⟩≤c_1` (gr-identities, last
line); the rise work `⟨Z_{i+1,l},R_iZ_{i,l}⟩≤c_2‖Z_{i,l}‖²+η` (gr-identities, second
line, with `‖T_ret‖` bounded); the insertion bound `‖𝒫_iv‖≤p‖v‖` (gr-loc, first line).
`gr_sum_Y`: `Y'≤2c_1+2(m+1)(P+1)4^Pη+(2c_2+5b_0p)Y` on `[0,B]`, and hence
(`gr_sum_first`) `Y≤(a/b)(e^{bB}-1)`.
-/

namespace SlabHeat3D.FiniteMin
open Finset Set

/-- Shifting the level index. -/
theorem sum_shift_i (N : ℕ → ℕ → ℝ) (hN : ∀ i l,0 ≤ N i l) (m P : ℕ) :
    ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else N (i-1) l) ≤
      ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l := by
  rw [sum_range_succ']
  simp only [if_true,mul_zero,sum_const_zero,add_zero,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  rw [sum_range_succ (fun i => ∑ l ∈ range (P+1),(4:ℝ)^l*N i l)]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => mul_nonneg (by positivity) (hN _ _))

/-- Shifting the insertion index costs `4`. -/
theorem sum_shift_l (N : ℕ → ℕ → ℝ) (hN : ∀ i l,0 ≤ N i l) (m P : ℕ) :
    ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if l=0 then 0 else N i (l-1)) ≤
      4*∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_range_succ',mul_sum,sum_range_succ (fun l => 4*((4:ℝ)^l*N i l))]
  simp only [if_true,mul_zero,add_zero,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun l _ => by ring))
    (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hN _ _)))

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0)

/-- The right side of the recursion. -/
noncomputable def recD : (i : ℕ) → ℕ → ℝ → E i
  | 0,0,r => A 0 (recZ A Pc Rs b0 src 0 0 r)+src r
  | 0,l+1,r => A 0 (recZ A Pc Rs b0 src 0 (l+1) r)+b0 • Pc 0 (recZ A Pc Rs b0 src 0 l r)
  | i+1,0,r => A (i+1) (recZ A Pc Rs b0 src (i+1) 0 r)+Rs i (recZ A Pc Rs b0 src i 0 r)
  | i+1,l+1,r => A (i+1) (recZ A Pc Rs b0 src (i+1) (l+1) r)+Rs i (recZ A Pc Rs b0 src i (l+1) r)+
      b0 • Pc (i+1) (recZ A Pc Rs b0 src (i+1) l r)

theorem recD_deriv {src : ℝ → E 0} (hs : Continuous src) (i l : ℕ) (r : ℝ) :
    HasDerivAt (recZ A Pc Rs b0 src i l) (recD A Pc Rs b0 src i l r) r := by
  rcases i with _|i <;> rcases l with _|l
  · exact (recZ_first A Pc Rs b0 hs r).1
  · exact (recZ_first A Pc Rs b0 hs r).2 l
  · exact (recZ_next A Pc Rs b0 hs i r).1
  · exact (recZ_next A Pc Rs b0 hs i r).2 l

theorem ins_work {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b0 p : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p)
    (x y : F) (P : F →L[ℝ] F) (hP : ‖P y‖ ≤ p*‖y‖) :
    2*inner ℝ x (b0 • P y) ≤ b0*p*(‖x‖^2+‖y‖^2) := by
  rw [inner_smul_right]
  have h1 := real_inner_le_norm x (P y)
  have h2 : ‖x‖*‖P y‖ ≤ p*(‖x‖*‖y‖) := by
    calc ‖x‖*‖P y‖ ≤ ‖x‖*(p*‖y‖) := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = _ := by ring
  have h3 : 2*(‖x‖*‖y‖) ≤ ‖x‖^2+‖y‖^2 := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have h4 : 0 ≤ b0*p := mul_nonneg hb hp
  nlinarith

/-- **The energy derivative of one tensor** (per-term bound). -/
theorem energy_term {c1 c2 η p B : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i l,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ i (v : E i),‖Pc i v‖ ≤ p*‖v‖) (i l : ℕ) {r : ℝ} (hr : r ∈ Icc 0 B)
    (N : ℕ → ℕ → ℝ) (hN : ∀ i l,N i l=‖recZ A Pc Rs b0 src i l r‖^2) :
    2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r) ≤
      (if i=0 ∧ l=0 then 2*c1 else 0)+(if i=0 then 0 else 2*(c2*N (i-1) l+η))+
        (if l=0 then 0 else b0*p*(N i l+N i (l-1))) := by
  rcases i with _|i <;> rcases l with _|l
  · simp only [recD,inner_add_right,and_self,if_true]
    have := hdis 0 (recZ A Pc Rs b0 src 0 0 r); have := hsrc r hr; simp; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis 0 (recZ A Pc Rs b0 src 0 (l+1) r)
    have := ins_work hb hp (recZ A Pc Rs b0 src 0 (l+1) r) (recZ A Pc Rs b0 src 0 l r) (Pc 0) (hP 0 _)
    simp [hN]; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis (i+1) (recZ A Pc Rs b0 src (i+1) 0 r)
    have := hrise r hr i 0
    simp [hN]; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis (i+1) (recZ A Pc Rs b0 src (i+1) (l+1) r)
    have := hrise r hr i (l+1)
    have := ins_work hb hp (recZ A Pc Rs b0 src (i+1) (l+1) r) (recZ A Pc Rs b0 src (i+1) l r) (Pc (i+1)) (hP _ _)
    simp [hN]; linarith

/-- **le:gr-sum, the differential inequality** `Y'≤a+bY` for
`Y=∑_{i≤m,l≤P}4^l‖Z_{i,l}‖²`, with `a=2c_1+2(m+1)(P+1)4^Pη`, `b=2c_2+5b_0p`. -/
theorem gr_sum_Y {src : ℝ → E 0} (hs : Continuous src) {c1 c2 η p B : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p) (hc2 : 0 ≤ c2) (hη : 0 ≤ η)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i l,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ i (v : E i),‖Pc i v‖ ≤ p*‖v‖) (m P : ℕ) :
    let Y := fun r => ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2
    let Y' := fun r => ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r))
    (∀ r,HasDerivAt Y (Y' r) r) ∧ Y 0=0 ∧
      ∀ r ∈ Icc 0 B,Y' r ≤ (2*c1+2*((m+1)*(P+1)*4^P)*η)+(2*c2+5*(b0*p))*Y r := by
  intro Y Y'
  refine ⟨fun r => ?_,?_,fun r hr => ?_⟩
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => ?_
    exact ((recD_deriv A Pc Rs b0 hs i l r).norm_sq).const_mul _
  · simp [Y,recZ_zero]
  set N := fun i l => ‖recZ A Pc Rs b0 src i l r‖^2 with hNd
  have hN : ∀ i l,0 ≤ N i l := fun i l => sq_nonneg _
  have hY : Y r=∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l := rfl
  have t := fun i l => energy_term A Pc Rs b0 src hb hp hdis hsrc hrise hP i l hr N (fun _ _ => rfl)
  -- pointwise split
  have pw : ∀ i l,(4:ℝ)^l*(2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r)) ≤
      (4:ℝ)^l*(if i=0 ∧ l=0 then 2*c1 else 0)+
      (2*c2*((4:ℝ)^l*(if i=0 then 0 else N (i-1) l))+2*η*((4:ℝ)^l*(if i=0 then 0 else 1)))+
      b0*p*((4:ℝ)^l*N i l*(if l=0 then 0 else 1)+(4:ℝ)^l*(if l=0 then 0 else N i (l-1))) := by
    intro i l
    have h4 : (0:ℝ) ≤ 4^l := by positivity
    refine (mul_le_mul_of_nonneg_left (t i l) h4).trans (le_of_eq ?_)
    rcases i with _|i <;> rcases l with _|l <;>
      simp only [Nat.succ_ne_zero,false_and,and_false,if_false,if_true,Nat.add_sub_cancel,and_self,zero_add,mul_zero,add_zero] <;> ring
  have s1 : ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 ∧ l=0 then 2*c1 else 0)=2*c1 := by
    rw [sum_eq_single 0 (fun i _ hi => sum_eq_zero fun l _ => by simp [hi]) (fun h => absurd (mem_range.2 (Nat.succ_pos m)) h)]
    rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) (fun h => absurd (mem_range.2 (Nat.succ_pos P)) h)]
    simp
  have s2 := sum_shift_i N hN m P
  have s3 := sum_shift_l N hN m P
  have s4 : ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else (1:ℝ)) ≤ (m+1)*(P+1)*4^P := by
    have : ∀ i l,l ∈ range (P+1) → (4:ℝ)^l*(if i=0 then 0 else (1:ℝ)) ≤ 4^P := by
      intro i l hl
      have : (4:ℝ)^l ≤ 4^P := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hl))
      by_cases hi : i=0
      · simp only [hi,if_true,mul_zero]; positivity
      · simp only [hi,if_false,mul_one]; exact this
    calc _ ≤ ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^P :=
          sum_le_sum fun i _ => sum_le_sum fun l hl => this i l hl
      _ = _ := by simp; ring
  have s5 : ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l*(if l=0 then 0 else (1:ℝ)) ≤ Y r := by
    rw [hY]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    have : 0 ≤ (4:ℝ)^l*N i l := mul_nonneg (by positivity) (hN i l)
    by_cases hl : l=0
    · rw [if_pos hl,mul_zero]; exact this
    · rw [if_neg hl,mul_one]
  have tot : Y' r ≤ 2*c1+(2*c2*(∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else N (i-1) l))+
      2*η*∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else (1:ℝ)))+
      b0*p*(∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l*(if l=0 then 0 else (1:ℝ))+
        ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if l=0 then 0 else N i (l-1))) := by
    rw [← s1]
    refine (sum_le_sum fun i _ => sum_le_sum fun l _ => pw i l).trans (le_of_eq ?_)
    simp only [mul_add,sum_add_distrib,mul_sum]
  have hbp : 0 ≤ b0*p := mul_nonneg hb hp
  have hYn : 0 ≤ Y r := by rw [hY]; exact sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (hN i l)
  rw [← hY] at s2 s3
  nlinarith [mul_le_mul_of_nonneg_left s2 (by linarith : (0:ℝ) ≤ 2*c2),mul_le_mul_of_nonneg_left s4 (by linarith : (0:ℝ) ≤ 2*η),
    mul_le_mul_of_nonneg_left (add_le_add s5 s3) hbp]

/-- **le:gr-sum, the first bound and the last insertion**: with `a`, `b` as in
`gr_sum_Y` and `b'=b+1`, `sup_{[0,B]}Y≤(a/b')(e^{b'B}-1)` and
`‖Z_{i,P}‖≤2^{-P}√(sup Y)` for `i≤m`. -/
theorem gr_sum_first {src : ℝ → E 0} (hs : Continuous src) {c1 c2 η p B : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p) (hc2 : 0 ≤ c2) (hη : 0 ≤ η)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i l,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ i (v : E i),‖Pc i v‖ ≤ p*‖v‖) (m P : ℕ) :
    let a := 2*c1+2*((m+1)*(P+1)*4^P)*η
    let b := 2*c2+5*(b0*p)+1
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2 ≤
      a/b*(Real.exp (b*r)-1)) ∧
    ∀ r ∈ Icc 0 B,∀ i ∈ range (m+1),‖recZ A Pc Rs b0 src i P r‖ ≤ (2:ℝ)^(-(P:ℤ))*Real.sqrt (a/b*(Real.exp (b*r)-1)) := by
  intro a b
  obtain ⟨hd,h0,hi⟩ := gr_sum_Y A Pc Rs b0 hs hb hp hc2 hη hdis hsrc hrise hP m P
  have hbp : 0 ≤ b0*p := mul_nonneg hb hp
  have hYn : ∀ r,0 ≤ ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2 :=
    fun r => sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (sq_nonneg _)
  have Yb := gronwall_affine _ _ (a:=a) (b:=b) (B:=B) (by positivity) hd h0 (fun r hr => by
    have := hi r hr; have := hYn r; simp only [a,b]; nlinarith)
  refine ⟨Yb,fun r hr i hi' => ?_⟩
  refine last_insertion_le P (norm_nonneg _) ((?_ : _ ≤ _).trans (Yb r hr))
  calc (4:ℝ)^P*‖recZ A Pc Rs b0 src i P r‖^2
      ≤ ∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2 :=
        single_le_sum (f:=fun l => (4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2)
          (fun l _ => mul_nonneg (by positivity) (sq_nonneg _)) (self_mem_range_succ P)
    _ ≤ _ := single_le_sum (f:=fun i => ∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2)
          (fun i _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (sq_nonneg _)) hi'

end SlabHeat3D.FiniteMin
