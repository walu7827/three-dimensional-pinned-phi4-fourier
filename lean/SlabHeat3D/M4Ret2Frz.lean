import SlabHeat3D.M4Ret2FaceT
import SlabHeat3D.M4DirSymNorm

/-!
# M4, le:dir-return second line: the realization of the weight against the frozen form, in norm

directional.tex, eq:dir-S and the proof of le:dir-return: the kernels are moved past the position
multipliers. One term `A=\mathrm{realMat}\,U(\mathrm{midK}_cf_E)(\mathrm{midK}_df_O)` of the realization equals
`\mathrm{posJ}_c\,P_E+\mathrm{posJ}_d\,P_O` with `P_E=\mathrm{realMat}\,F(\mathrm{midK}_1f_E)0`,
`P_O=\mathrm{realMat}\,F\,0(\mathrm{midK}_1f_O)` built on the free root `F`, up to
`O(LR/n)` (midpoint against left point, `midK_left`), `O(L/n)` (the root against the position multiplier,
`realMat_posE`, `realMat_posO`) and `O(‖U-F‖)` (`realMat_root`): `realMat_frozen`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem fromBlocks_sub' (A B C D A' B' C' D' : Matrix I I ℝ) :
    (fromBlocks A B C D : Matrix J J ℝ)-fromBlocks A' B' C' D'=fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  ext i j; rcases i with i|i <;> rcases j with j|j <;> simp

theorem realMat_add' (U E O : Matrix I I ℝ) : realMat U E O=realMat U E 0+realMat U 0 O := by
  simp only [realMat,Matrix.mul_zero,Matrix.zero_mul,neg_zero,add_zero,zero_add,smul_zero,fromBlocks_add]

theorem realMat_subE (U E E' : Matrix I I ℝ) : realMat U E 0-realMat U E' 0=realMat U (E-E') 0 := by
  simp only [realMat,fromBlocks_sub']
  congr 1
  · simp only [Matrix.mul_sub,Matrix.sub_mul]
  · simp
  · simp
  · simp only [← smul_sub,Matrix.mul_sub,Matrix.sub_mul]; congr 1; abel

theorem realMat_subO (U O O' : Matrix I I ℝ) : realMat U 0 O-realMat U 0 O'=realMat U 0 (O-O') := by
  simp only [realMat,fromBlocks_sub']
  congr 1
  · simp
  · simp only [Matrix.mul_sub]
  · simp only [Matrix.sub_mul]; abel
  · simp

theorem m2 {X Y : Matrix I I ℝ} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) (hx0 : 0 ≤ x) : ‖X*Y‖ ≤ x*y :=
  (l2_opNorm_mul _ _).trans (mul_le_mul hx hy (norm_nonneg _) hx0)

/-- **Changing the root** in the realization. -/
theorem realMat_root {U F E O : Matrix I I ℝ} {u e d : ℝ} (hU : ‖U‖ ≤ u) (hF : ‖F‖ ≤ u) (hE : ‖E‖ ≤ e)
    (hO : ‖O‖ ≤ e) (hd : ‖U-F‖ ≤ d) :
    ‖realMat U E O-realMat F E O‖ ≤ 4*(d*e*u)+2*(d*e) := by
  have u0 := (norm_nonneg U).trans hU
  have e0 := (norm_nonneg E).trans hE
  have d0 := (norm_nonneg _).trans hd
  have b1 : ‖U*E*U-F*E*F‖ ≤ 2*(d*e*u) := by
    have e1 : U*E*U-F*E*F=(U-F)*E*U+F*E*(U-F) := by noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have := m2 (m2 hd hE d0) hU (by positivity)
    have := m2 (m2 hF hE u0) hd (by positivity)
    nlinarith
  have b2 : ‖U*O-F*O‖ ≤ d*e := by rw [← Matrix.sub_mul]; exact m2 hd hO d0
  have b3 : ‖-(O*U)- -(O*F)‖ ≤ d*e := by
    rw [neg_sub_neg,← Matrix.mul_sub,show F-U=-(U-F) by abel,Matrix.mul_neg,norm_neg]
    have := m2 hO hd e0; linarith
  have b4 : ‖(1/2:ℝ) • (U*U*E+E*(U*U))-(1/2:ℝ) • (F*F*E+E*(F*F))‖ ≤ 2*(d*e*u) := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have e1 : U*U*E+E*(U*U)-(F*F*E+E*(F*F))=(U-F)*U*E+F*(U-F)*E+(E*(U-F)*U+E*F*(U-F)) := by noncomm_ring
    rw [e1]
    have := norm_add_le ((U-F)*U*E+F*(U-F)*E) (E*(U-F)*U+E*F*(U-F))
    have := norm_add_le ((U-F)*U*E) (F*(U-F)*E)
    have := norm_add_le (E*(U-F)*U) (E*F*(U-F))
    have := m2 (m2 hd hU d0) hE (by positivity)
    have := m2 (m2 hF hd u0) hE (by positivity)
    have := m2 (m2 hE hd e0) hU (by positivity)
    have := m2 (m2 hE hF e0) hd (by positivity)
    nlinarith
  have e : realMat U E O-realMat F E O=fromBlocks (U*E*U-F*E*F) (U*O-F*O) (-(O*U)- -(O*F))
      ((1/2:ℝ) • (U*U*E+E*(U*U))-(1/2:ℝ) • (F*F*E+E*(F*F))) := by
    simp only [realMat,fromBlocks_sub']
  rw [e]
  refine (fromBlocks_norm_le _ _ _ _).trans ?_
  linarith

/-- **The midpoint factor against the left point**: `‖\mathrm{midK}_cf-P_c\,\mathrm{midK}_1f‖≤\frac{LR}{2n}F_1`. -/
theorem midK_left {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|c x-c y| ≤ L*|x-y|)
    {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) {F1 : ℝ} (hF1 : 0 ≤ F1)
    (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1) (hn : 0<n) :
    ‖midK n c f-posMul (n:=n) (M:=M) c*midK n (fun _ => 1) f‖ ≤ L*R/(2*n)*F1 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  set k := L*R/(2*n)
  have hk : 0 ≤ k := by positivity
  have pt : ∀ l l' : I,|(midK n c f-posMul (n:=n) (M:=M) c*midK n (fun _ => 1) f) l l'| ≤
      k*|f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)| := by
    intro l l'
    simp only [sub_apply,posMul,diagonal_mul,midK,one_mul]
    rw [← sub_mul,abs_mul]
    by_cases h : f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)=0
    · rw [h]; simp
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hd : |((l.1:ℕ):ℤ)-(l'.1:ℕ)| ≤ R := by
      by_contra hc'; push Not at hc'; exact h (hf _ _ hc')
    have hd' : |((l'.1:ℕ):ℝ)-(l.1:ℕ)| ≤ R := by
      have : |((l'.1:ℕ):ℝ)-(l.1:ℕ)|=((|((l.1:ℕ):ℤ)-(l'.1:ℕ)|:ℤ):ℝ) := by
        push_cast; rw [abs_sub_comm]
      rw [this]; exact_mod_cast hd
    have hl := l.1.isLt; have hl' := l'.1.isLt
    have m1 : ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        have : ((l.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hl
        have : ((l'.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hl'
        linarith
    have m2' : (((l.1:ℕ):ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hn0]; exact_mod_cast Nat.lt_succ_iff.mp hl
    refine (hc _ m1 _ m2').trans ?_
    have e : (((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)-((l.1:ℕ):ℝ)/n=(((l'.1:ℕ):ℝ)-(l.1:ℕ))/(2*n) := by
      field_simp; ring
    rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n)]
    simp only [k]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd' (by positivity)) hL
  refine rc_norm (by positivity) ⟨fun l => ?_,fun l' => ?_⟩
  · calc _ ≤ ∑ u,k*|f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)| := sum_le_sum fun u _ => pt l u
      _ ≤ k*F1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF l) hk
  · calc _ ≤ ∑ u,k*|f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)| := sum_le_sum fun u _ => pt u l'
      _ ≤ k*F1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF' l') hk

theorem posJ_fromBlocks (c : ℝ → ℝ) (A D : Matrix I I ℝ) :
    posJ (n:=n) (M:=M) c*fromBlocks A 0 0 D=fromBlocks (posMul c*A) 0 0 (posMul c*D) := by
  simp [posJ,fromBlocks_multiply]

theorem posJ_fromBlocksO (c : ℝ → ℝ) (B C : Matrix I I ℝ) :
    posJ (n:=n) (M:=M) c*fromBlocks 0 B C 0=fromBlocks 0 (posMul c*B) (posMul c*C) 0 := by
  simp [posJ,fromBlocks_multiply]

/-- **The root past the position multiplier, even part.** -/
theorem realMat_posE {F K : Matrix I I ℝ} {c : ℝ → ℝ} {f k q : ℝ} (hF : ‖F‖ ≤ f) (hK : ‖K‖ ≤ k)
    (hq : ‖posMul (n:=n) (M:=M) c*F-F*posMul c‖ ≤ q) :
    ‖realMat F (posMul c*K) 0-posJ c*realMat F K 0‖ ≤ q*k*f+q*f*k := by
  have f0 := (norm_nonneg F).trans hF
  have k0 := (norm_nonneg K).trans hK
  have q0 := (norm_nonneg _).trans hq
  have e : realMat F (posMul c*K) 0-posJ c*realMat F K 0=
      fromBlocks (-((posMul c*F-F*posMul c)*K*F)) 0 0 (-((1/2:ℝ) • (F*(posMul c*F-F*posMul c)+(posMul c*F-F*posMul c)*F)*K)) := by
    have : realMat F K 0=fromBlocks (F*K*F) 0 0 ((1/2:ℝ) • (F*F*K+K*(F*F))) := by
      simp [realMat]
    rw [this,posJ_fromBlocks]
    simp only [realMat,Matrix.mul_zero,Matrix.zero_mul,neg_zero,fromBlocks_sub',sub_zero]
    congr 1
    · noncomm_ring
    · rw [Matrix.mul_smul,← smul_sub,Matrix.smul_mul,← smul_neg]; congr 1; noncomm_ring
  rw [e]
  refine (fromBlocks_norm_le _ _ _ _).trans ?_
  rw [norm_neg,norm_neg,norm_zero,Matrix.smul_mul,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have h1 := m2 (m2 hq hK q0) hF (by positivity)
  have h2 := norm_add_le (F*(posMul c*F-F*posMul c)) ((posMul c*F-F*posMul c)*F)
  have h3 := m2 hF hq f0
  have h4 := m2 hq hF q0
  have h5 : ‖(F*(posMul c*F-F*posMul c)+(posMul c*F-F*posMul c)*F)*K‖ ≤ (f*q+q*f)*k :=
    m2 (h2.trans (add_le_add h3 h4)) hK (by positivity)
  nlinarith

/-- **The root past the position multiplier, odd part.** -/
theorem realMat_posO {F K : Matrix I I ℝ} {c : ℝ → ℝ} {k q : ℝ} (hK : ‖K‖ ≤ k)
    (hq : ‖posMul (n:=n) (M:=M) c*F-F*posMul c‖ ≤ q) :
    ‖realMat F 0 (posMul c*K)-posJ c*realMat F 0 K‖ ≤ q*k := by
  have q0 := (norm_nonneg _).trans hq
  have e : realMat F 0 (posMul c*K)-posJ c*realMat F 0 K=
      fromBlocks 0 (-((posMul c*F-F*posMul c)*K)) 0 0 := by
    have : realMat F 0 K=fromBlocks 0 (F*K) (-(K*F)) 0 := by simp [realMat]
    rw [this,posJ_fromBlocksO]
    simp only [realMat,Matrix.mul_zero,Matrix.zero_mul,neg_zero,fromBlocks_sub',sub_zero,add_zero,smul_zero]
    congr 1
    · noncomm_ring
    · noncomm_ring
  rw [e]
  refine (fromBlocks_norm_le _ _ _ _).trans ?_
  rw [norm_neg,norm_zero]
  have := m2 hq hK q0
  linarith

/-- **One term of the realization against the frozen form**, in norm. -/
theorem realMat_frozen {U F : Matrix I I ℝ} {c d : ℝ → ℝ} {fE fO : ℤ → Face M → ℝ} {u e dd q m : ℝ}
    (hU : ‖U‖ ≤ u) (hF : ‖F‖ ≤ u) (hd : ‖U-F‖ ≤ dd)
    (hcE : ‖midK n c fE‖ ≤ e) (hdO : ‖midK n d fO‖ ≤ e) (h1E : ‖midK n (fun _ => 1) fE‖ ≤ e)
    (h1O : ‖midK n (fun _ => 1) fO‖ ≤ e)
    (hmE : ‖midK n c fE-posMul (n:=n) (M:=M) c*midK n (fun _ => 1) fE‖ ≤ m)
    (hmO : ‖midK n d fO-posMul (n:=n) (M:=M) d*midK n (fun _ => 1) fO‖ ≤ m)
    (hqc : ‖posMul (n:=n) (M:=M) c*F-F*posMul c‖ ≤ q) (hqd : ‖posMul (n:=n) (M:=M) d*F-F*posMul d‖ ≤ q) :
    ‖realMat U (midK n c fE) (midK n d fO)-(posJ c*realMat F (midK n (fun _ => 1) fE) 0+
      posJ d*realMat F 0 (midK n (fun _ => 1) fO))‖ ≤
      4*(dd*e*u)+2*(dd*e)+2*(2*(u*u*m)+2*(u*m))+2*(q*e*u)+q*e := by
  have u0 := (norm_nonneg U).trans hU
  have e0 := (norm_nonneg _).trans hcE
  have m0 := (norm_nonneg _).trans hmE
  have z0 : ‖(0 : Matrix I I ℝ)‖ ≤ m := by rw [norm_zero]; exact m0
  set E := midK n c fE
  set O := midK n d fO
  set KE := midK n (fun _ => 1) fE
  set KO := midK n (fun _ => 1) fO
  have e1 : realMat U E O-(posJ c*realMat F KE 0+posJ d*realMat F 0 KO)=
      (realMat U E O-realMat F E O)+realMat F (E-posMul c*KE) 0+(realMat F (posMul c*KE) 0-posJ c*realMat F KE 0)+
        realMat F 0 (O-posMul d*KO)+(realMat F 0 (posMul d*KO)-posJ d*realMat F 0 KO) := by
    rw [← realMat_subE,← realMat_subO,realMat_add' F E O]; abel
  rw [e1]
  have t1 := realMat_root hU hF hcE hdO hd
  have t2 := realMat_norm_le hF hmE z0
  have t3 := realMat_posE hF h1E hqc
  have t4 := realMat_norm_le hF z0 hmO
  have t5 := realMat_posO (F:=F) h1O hqd
  have := norm_add_le ((realMat U E O-realMat F E O)+realMat F (E-posMul c*KE) 0+
    (realMat F (posMul c*KE) 0-posJ c*realMat F KE 0)+realMat F 0 (O-posMul d*KO)) (realMat F 0 (posMul d*KO)-posJ d*realMat F 0 KO)
  have := norm_add_le ((realMat U E O-realMat F E O)+realMat F (E-posMul c*KE) 0+
    (realMat F (posMul c*KE) 0-posJ c*realMat F KE 0)) (realMat F 0 (O-posMul d*KO))
  have := norm_add_le ((realMat U E O-realMat F E O)+realMat F (E-posMul c*KE) 0)
    (realMat F (posMul c*KE) 0-posJ c*realMat F KE 0)
  have := norm_add_le (realMat U E O-realMat F E O) (realMat F (E-posMul c*KE) 0)
  nlinarith

end
end SlabHeat3D
