import SlabHeat3D.M4GrSumY

/-!
# M4: the first bound of le:gr-sum with the insertion bound along the recursion

growing.tex, le:gr-loc first line: `‖𝒫_jZ‖≤Cj‖Z‖+negligible` for `Z` as in (gr-coarse-in),
not as an operator bound; and the proof of le:gr-sum uses it on the tensors `Z_{i,l}` of the
recursion. `gr_sum_first2` is `gr_sum_first` with `‖𝒫_iZ_{i,l}(r)‖≤p‖Z_{i,l}(r)‖+q` required
only on the recursion (`i≤m`, `l<P`), and the rise work only for `i<m`, `l≤P`:
`Y'≤a+bY` with `a=2c_1+(m+1)(P+1)4^P(2η+b_0q²)`, `b=2c_2+5b_0p+b_0`.
-/

namespace SlabHeat3D.FiniteMin
open Finset Set

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0)

theorem ins_work2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b0 p q : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p)
    (x y : F) (P : F →L[ℝ] F) (hP : ‖P y‖ ≤ p*‖y‖+q) :
    2*inner ℝ x (b0 • P y) ≤ b0*p*(‖x‖^2+‖y‖^2)+b0*(‖x‖^2+q^2) := by
  rw [inner_smul_right]
  have h1 := real_inner_le_norm x (P y)
  have h2 : ‖x‖*‖P y‖ ≤ p*(‖x‖*‖y‖)+‖x‖*q := by
    calc ‖x‖*‖P y‖ ≤ ‖x‖*(p*‖y‖+q) := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = _ := by ring
  have h3 : 2*(‖x‖*‖y‖) ≤ ‖x‖^2+‖y‖^2 := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have h5 : 2*(‖x‖*q) ≤ ‖x‖^2+q^2 := by nlinarith [sq_nonneg (‖x‖-q)]
  have h4 : 0 ≤ b0*p := mul_nonneg hb hp
  nlinarith

theorem energy_term2 {c1 c2 η p q B : ℝ} {m P : ℕ} (hb : 0 ≤ b0) (hp : 0 ≤ p)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ≤ P,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l < P,‖Pc i (recZ A Pc Rs b0 src i l r)‖ ≤ p*‖recZ A Pc Rs b0 src i l r‖+q)
    (i l : ℕ) (hi : i ≤ m) (hl : l ≤ P) {r : ℝ} (hr : r ∈ Icc 0 B)
    (N : ℕ → ℕ → ℝ) (hN : ∀ i l,N i l=‖recZ A Pc Rs b0 src i l r‖^2) :
    2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r) ≤
      (if i=0 ∧ l=0 then 2*c1 else 0)+(if i=0 then 0 else 2*(c2*N (i-1) l+η))+
        (if l=0 then 0 else b0*p*(N i l+N i (l-1))+b0*(N i l+q^2)) := by
  rcases i with _|i <;> rcases l with _|l
  · simp only [recD,inner_add_right,and_self,if_true]
    have := hdis 0 (recZ A Pc Rs b0 src 0 0 r); have := hsrc r hr; simp; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis 0 (recZ A Pc Rs b0 src 0 (l+1) r)
    have := ins_work2 hb hp (recZ A Pc Rs b0 src 0 (l+1) r) (recZ A Pc Rs b0 src 0 l r) (Pc 0)
      (hP r hr 0 hi l (by omega))
    simp [hN]; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis (i+1) (recZ A Pc Rs b0 src (i+1) 0 r)
    have := hrise r hr i (by omega) 0 hl
    simp [hN]; linarith
  · simp only [recD,inner_add_right,mul_add]
    have := hdis (i+1) (recZ A Pc Rs b0 src (i+1) (l+1) r)
    have := hrise r hr i (by omega) (l+1) hl
    have := ins_work2 hb hp (recZ A Pc Rs b0 src (i+1) (l+1) r) (recZ A Pc Rs b0 src (i+1) l r) (Pc (i+1))
      (hP r hr (i+1) hi l (by omega))
    simp [hN]; linarith

theorem count_le (m P : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i l,0 ≤ f i l ∧ f i l ≤ 1) :
    ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*f i l ≤ (m+1)*(P+1)*4^P := by
  have : ∀ i l,l ∈ range (P+1) → (4:ℝ)^l*f i l ≤ 4^P := by
    intro i l hl
    have : (4:ℝ)^l ≤ 4^P := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hl))
    have h4 : (0:ℝ) ≤ 4^l := by positivity
    nlinarith [hf i l]
  calc _ ≤ ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^P :=
        sum_le_sum fun i _ => sum_le_sum fun l hl => this i l hl
    _ = _ := by simp; ring

/-- `Y'≤a+bY` with the insertion bound along the recursion. -/
theorem gr_sum_Y2 {src : ℝ → E 0} (hs : Continuous src) {c1 c2 η p q B : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p) (hc2 : 0 ≤ c2)
    (hη : 0 ≤ η) (m P : ℕ)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ≤ P,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l < P,‖Pc i (recZ A Pc Rs b0 src i l r)‖ ≤ p*‖recZ A Pc Rs b0 src i l r‖+q) :
    let Y := fun r => ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2
    let Y' := fun r => ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r))
    (∀ r,HasDerivAt Y (Y' r) r) ∧ Y 0=0 ∧
      ∀ r ∈ Icc 0 B,Y' r ≤ (2*c1+((m+1)*(P+1)*4^P)*(2*η+b0*q^2))+(2*c2+5*(b0*p)+b0)*Y r := by
  intro Y Y'
  refine ⟨fun r => ?_,?_,fun r hr => ?_⟩
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => ?_
    exact ((recD_deriv A Pc Rs b0 hs i l r).norm_sq).const_mul _
  · simp [Y,recZ_zero]
  set N := fun i l => ‖recZ A Pc Rs b0 src i l r‖^2 with hNd
  have hN : ∀ i l,0 ≤ N i l := fun i l => sq_nonneg _
  have hY : Y r=∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l := rfl
  have pw : ∀ i ∈ range (m+1),∀ l ∈ range (P+1),(4:ℝ)^l*(2*inner ℝ (recZ A Pc Rs b0 src i l r) (recD A Pc Rs b0 src i l r)) ≤
      (4:ℝ)^l*(if i=0 ∧ l=0 then 2*c1 else 0)+
      (2*c2*((4:ℝ)^l*(if i=0 then 0 else N (i-1) l))+2*η*((4:ℝ)^l*(if i=0 then 0 else 1)))+
      (b0*p*((4:ℝ)^l*N i l*(if l=0 then 0 else 1)+(4:ℝ)^l*(if l=0 then 0 else N i (l-1)))+
        b0*((4:ℝ)^l*N i l*(if l=0 then 0 else 1))+b0*q^2*((4:ℝ)^l*(if l=0 then 0 else 1))) := by
    intro i hi l hl
    have h4 : (0:ℝ) ≤ 4^l := by positivity
    have t := energy_term2 A Pc Rs b0 src hb hp hdis hsrc hrise hP i l (Nat.lt_succ_iff.1 (mem_range.1 hi))
      (Nat.lt_succ_iff.1 (mem_range.1 hl)) hr N (fun _ _ => rfl)
    refine (mul_le_mul_of_nonneg_left t h4).trans (le_of_eq ?_)
    rcases i with _|i <;> rcases l with _|l <;>
      simp only [Nat.succ_ne_zero,false_and,and_false,if_false,if_true,Nat.add_sub_cancel,and_self,zero_add,mul_zero,add_zero] <;> ring
  have s1 : ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 ∧ l=0 then 2*c1 else 0)=2*c1 := by
    rw [sum_eq_single 0 (fun i _ hi => sum_eq_zero fun l _ => by simp [hi]) (fun h => absurd (mem_range.2 (Nat.succ_pos m)) h)]
    rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) (fun h => absurd (mem_range.2 (Nat.succ_pos P)) h)]
    simp
  have s2 := sum_shift_i N hN m P
  have s3 := sum_shift_l N hN m P
  have s4 := count_le m P (fun i _ => if i=0 then 0 else (1:ℝ)) (fun i _ => by dsimp only; split_ifs <;> norm_num)
  have s4' := count_le m P (fun _ l => if l=0 then 0 else (1:ℝ)) (fun _ l => by dsimp only; split_ifs <;> norm_num)
  have s5 : ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l*(if l=0 then 0 else (1:ℝ)) ≤ Y r := by
    rw [hY]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    have : 0 ≤ (4:ℝ)^l*N i l := mul_nonneg (by positivity) (hN i l)
    by_cases hl : l=0
    · rw [if_pos hl,mul_zero]; exact this
    · rw [if_neg hl,mul_one]
  have tot : Y' r ≤ 2*c1+(2*c2*(∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else N (i-1) l))+
      2*η*∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if i=0 then 0 else (1:ℝ)))+
      (b0*p*(∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l*(if l=0 then 0 else (1:ℝ))+
        ∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if l=0 then 0 else N i (l-1)))+
        b0*∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*N i l*(if l=0 then 0 else (1:ℝ))+
        b0*q^2*∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*(if l=0 then 0 else (1:ℝ))) := by
    rw [← s1]
    refine (sum_le_sum fun i hi => sum_le_sum fun l hl => pw i hi l hl).trans (le_of_eq ?_)
    simp only [mul_add,sum_add_distrib,mul_sum]
  have hbp : 0 ≤ b0*p := mul_nonneg hb hp
  have hbq : 0 ≤ b0*q^2 := mul_nonneg hb (sq_nonneg q)
  have hYn : 0 ≤ Y r := by rw [hY]; exact sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (hN i l)
  rw [← hY] at s2 s3
  nlinarith [mul_le_mul_of_nonneg_left s2 (by linarith : (0:ℝ) ≤ 2*c2),mul_le_mul_of_nonneg_left s4 (by linarith : (0:ℝ) ≤ 2*η),
    mul_le_mul_of_nonneg_left (add_le_add s5 s3) hbp,mul_le_mul_of_nonneg_left s5 hb,mul_le_mul_of_nonneg_left s4' hbq]

/-- **le:gr-sum, first bound and last insertion**, with the insertion bound along the
recursion: `sup Y≤(a/b)(e^{bB}-1)`, `‖Z_{i,P}‖≤2^{-P}√(sup Y)`, `a=2c_1+(m+1)(P+1)4^P(2η+b_0q²)`,
`b=2c_2+5b_0p+b_0+1`. -/
theorem gr_sum_first2 {src : ℝ → E 0} (hs : Continuous src) {c1 c2 η p q B : ℝ} (hb : 0 ≤ b0) (hp : 0 ≤ p)
    (hc2 : 0 ≤ c2) (hη : 0 ≤ η) (hc1 : 0 ≤ c1) (m P : ℕ)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ 0)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (recZ A Pc Rs b0 src 0 0 r) (src r) ≤ c1)
    (hrise : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ≤ P,inner ℝ (recZ A Pc Rs b0 src (i+1) l r) (Rs i (recZ A Pc Rs b0 src i l r)) ≤
      c2*‖recZ A Pc Rs b0 src i l r‖^2+η)
    (hP : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l < P,‖Pc i (recZ A Pc Rs b0 src i l r)‖ ≤ p*‖recZ A Pc Rs b0 src i l r‖+q) :
    let a := 2*c1+((m+1)*(P+1)*4^P)*(2*η+b0*q^2)
    let b := 2*c2+5*(b0*p)+b0+1
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖recZ A Pc Rs b0 src i l r‖^2 ≤
      a/b*(Real.exp (b*r)-1)) ∧
    ∀ r ∈ Icc 0 B,∀ i ∈ range (m+1),‖recZ A Pc Rs b0 src i P r‖ ≤ (2:ℝ)^(-(P:ℤ))*Real.sqrt (a/b*(Real.exp (b*r)-1)) := by
  intro a b
  obtain ⟨hd,h0,hi⟩ := gr_sum_Y2 A Pc Rs b0 hs hb hp hc2 hη m P hdis hsrc hrise hP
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
