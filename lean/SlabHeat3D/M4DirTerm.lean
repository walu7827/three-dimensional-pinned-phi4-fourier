import SlabHeat3D.M4DirCoef

/-!
# M4: the hypotheses of the one-leg transport for one term of a symbol

directional.tex, le:dir-transport: for one term `c(t,x)Ω^2E(k)` (or `d(t,x)ΩO(k)`) of a symbol on the
actual slab, the kernels are the plane-wave kernels of the trigonometric factor (`evenK`, `oddK`) and the
position factor is cut to `[-1,2]` (`clampF`), which changes nothing on the slab. Here the local
hypotheses of `transport_leg` (midpoint-kernel bounds, face-weight moves, periodic-kernel sums) are
derived from the data.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-! ### The slab samples positions only in `[0,1]` -/

theorem mid_mem (l l' : I) : ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)) ∈ Icc (0:ℝ) 1 := by
  have h1 : ((l.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.1.isLt
  have h2 : ((l'.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l'.1.isLt
  rcases Nat.eq_zero_or_pos n with h|h
  · subst h; simp
  have hn : (0:ℝ)<n := by exact_mod_cast h
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity)]; linarith

theorem pos_mem (l : I) : (((l.1:ℕ):ℝ)/n) ∈ Icc (0:ℝ) 1 := by
  have h1 : ((l.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.1.isLt
  rcases Nat.eq_zero_or_pos n with h|h
  · subst h; simp
  have hn : (0:ℝ)<n := by exact_mod_cast h
  exact ⟨by positivity,(div_le_one hn).mpr h1⟩

theorem midK_congr {c c' : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1,c x=c' x) (f : ℤ → Face M → ℝ) :
    midK n c f=midK n c' f := by
  ext l l'; simp only [midK]; rw [h _ (mid_mem (n:=n) (M:=M) l l')]

theorem posMul_congr {c c' : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1,c x=c' x) :
    posMul (n:=n) (M:=M) c=posMul c' := by
  ext l l'; simp only [posMul,diagonal_apply]; rw [h _ (pos_mem (n:=n) (M:=M) l)]

theorem posJ_congr {c c' : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1,c x=c' x) :
    posJ (n:=n) (M:=M) c=posJ c' := by
  rw [posJ,posJ,posMul_congr h]

/-! ### Midpoint kernels of a cut position factor -/

/-- **The midpoint data of a cut factor**: `clampF g` with `|g|,|g'|≤C` on `[-1,2]` and a point kernel
of mass `A` and range `R` satisfy `GoodMid C C R A`. -/
theorem gm_clampF {g g' : ℝ → ℝ} (hd : ∀ x,HasDerivAt g (g' x) x) {C : ℝ}
    (hC : ∀ x ∈ Icc (-1:ℝ) 2,|g x| ≤ C ∧ |g' x| ≤ C) {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ}
    (hf : PtSum A R f) : GoodMid (n:=n) C C R A (fun y => 1*clampF g y) f := by
  refine ⟨fun x y => ?_,fun x => ?_,ptsum_range hf,fun v => (ptsum_l1 hf v).1,fun v => (ptsum_l1 hf v).2.1⟩
  · simpa only [one_mul] using clampF_lip hd (fun x hx => (hC x hx).2) x y
  · simpa only [one_mul] using clampF_bd (fun x hx => (hC x hx).1) x

theorem gw_pt {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) : GoodWrap (n:=n) A f :=
  ⟨fun v => (ptsum_l1 hf v).2.2.1,fun v => (ptsum_l1 hf v).2.2.2⟩

theorem ptsum_mass {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) : 0 ≤ A := by
  obtain ⟨ι,F,a,h,-,hA,-⟩ := hf
  exact (sum_nonneg fun i _ => abs_nonneg (a i)).trans hA

/-- A face weight moves through a midpoint kernel of range `R` at the cost `e^{sR}`. -/
theorem midK_face {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) {c : ℝ → ℝ} {c0 F1 : ℝ}
    (hc : ∀ x,|c x| ≤ c0) (hF : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1)
    {s : ℝ} (hs : 0 ≤ s) (u : I) :
    ∑ l,Real.exp (-s*faceDepth l)*(abs (midK n c f l u)) ≤
      Real.exp (s*R)*(c0*F1)*Real.exp (-s*faceDepth u) := by
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hc 0)
  have pt : ∀ l,Real.exp (-s*faceDepth l)*(abs (midK n c f l u)) ≤
      Real.exp (s*R)*Real.exp (-s*faceDepth u)*(c0*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))) := by
    intro l
    by_cases h0 : midK n c f l u=0
    · rw [h0,abs_zero,mul_zero]; positivity
    have hn : ¬ (R+1 ≤ l.1.val-u.1.val ∨ R+1 ≤ u.1.val-l.1.val) := fun hc => h0 (midK_range hf c l u hc)
    push Not at hn
    obtain ⟨h1,h2⟩ := hn
    have hl := l.1.isLt; have hu := u.1.isLt
    have hd : (faceDepth u:ℝ) ≤ faceDepth l+R := by
      unfold faceDepth; exact_mod_cast (by omega : min u.1.val (n-u.1.val) ≤ min l.1.val (n-l.1.val)+R)
    have e1 : Real.exp (-s*faceDepth l) ≤ Real.exp (s*R)*Real.exp (-s*faceDepth u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have e2 : (abs (midK n c f l u)) ≤ c0*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) := by
      simp only [midK]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)
    exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  refine (sum_le_sum fun l _ => pt l).trans ?_
  rw [← mul_sum,← mul_sum]
  have := mul_le_mul_of_nonneg_left (hF u) hc0
  calc _ ≤ Real.exp (s*R)*Real.exp (-s*faceDepth u)*(c0*F1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _=_ := by ring

/-- Row and column sums of a periodic kernel are its wrapped `ℓ^1` sums. -/
theorem perK_rows {F1 : ℝ} {f : ℤ → Face M → ℝ} (w : GoodWrap (n:=n) F1 f) :
    (∀ l,∑ u,(abs (perK (n:=n) (M:=M) (wrapP f) l u)) ≤ F1) ∧
      ∀ u,∑ l,(abs (perK (n:=n) (M:=M) (wrapP f) l u)) ≤ F1 :=
  ⟨fun l => w.1 l,fun u => w.2 u⟩

/-- The friction sums `½(K E+E K)` from the row/column sums of `K` and `E`. -/
theorem fric_rows (K E : Matrix I I ℝ) {a b : ℝ} (hKr : ∀ l,∑ u,(abs (K l u)) ≤ a) (hKc : ∀ u,∑ l,(abs (K l u)) ≤ a)
    (hEr : ∀ l,∑ u,(abs (E l u)) ≤ b) (hEc : ∀ u,∑ l,(abs (E l u)) ≤ b) :
    (∀ l,∑ l',(abs (((1/2:ℝ) • (K*E+E*K)) l l')) ≤ a*b) ∧ ∀ l',∑ l,(abs (((1/2:ℝ) • (K*E+E*K)) l l')) ≤ a*b := by
  have pt : ∀ l l',(abs (((1/2:ℝ) • (K*E+E*K)) l l')) ≤ (1/2)*(abs ((K*E) l l'))+(1/2)*(abs ((E*K) l l')) := by
    intro l l'
    simp only [smul_apply,add_apply,smul_eq_mul]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have := abs_add_le ((K*E) l l') ((E*K) l l')
    linarith
  constructor
  · intro l
    have a1 := row_mul K E hKr hEr l
    have a2 := row_mul E K hEr hKr l
    calc _ ≤ ∑ l',((1/2)*(abs ((K*E) l l'))+(1/2)*(abs ((E*K) l l'))) := sum_le_sum fun l' _ => pt l l'
      _=(1/2)*∑ l',(abs ((K*E) l l'))+(1/2)*∑ l',(abs ((E*K) l l')) := by rw [sum_add_distrib,mul_sum,mul_sum]
      _ ≤ _ := by linarith
  · intro l'
    have a1 := col_mul K E hKc hEc l'
    have a2 := col_mul E K hEc hKc l'
    calc _ ≤ ∑ l,((1/2)*(abs ((K*E) l l'))+(1/2)*(abs ((E*K) l l'))) := sum_le_sum fun l _ => pt l l'
      _=(1/2)*∑ l,(abs ((K*E) l l'))+(1/2)*∑ l,(abs ((E*K) l l')) := by rw [sum_add_distrib,mul_sum,mul_sum]
      _ ≤ _ := by linarith

end
end SlabHeat3D
