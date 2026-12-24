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
open scoped Matrix.Norms.L2Operator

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

/-! ### Row and column sums, and the norm of the off-diagonal correction -/

/-- Row and column sums at most `r`. -/
def RC {X : Type*} [Fintype X] (A : Matrix X X ℝ) (r : ℝ) : Prop :=
  (∀ i,∑ j,(abs (A i j)) ≤ r) ∧ ∀ j,∑ i,(abs (A i j)) ≤ r

theorem rc_nonneg {X : Type*} [Fintype X] [Nonempty X] {A : Matrix X X ℝ} {r : ℝ} (h : RC A r) : 0 ≤ r :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h.1 (Classical.arbitrary X))

theorem rc_mono {X : Type*} [Fintype X] {A : Matrix X X ℝ} {r r' : ℝ} (h : RC A r) (hr : r ≤ r') : RC A r' :=
  ⟨fun i => (h.1 i).trans hr,fun j => (h.2 j).trans hr⟩

theorem rc_mul {X : Type*} [Fintype X] {A B : Matrix X X ℝ} {a b : ℝ} (hA : RC A a) (hB : RC B b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : RC (A*B) (a*b) := by
  constructor
  · intro i
    calc ∑ j,(abs ((A*B) i j)) ≤ ∑ j,∑ k,(abs (A i k))*(abs (B k j)) := Finset.sum_le_sum fun j _ => by
          rw [mul_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _=∑ k,(abs (A i k))*∑ j,(abs (B k j)) := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ k,(abs (A i k))*b := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB.1 k) (abs_nonneg _)
      _ ≤ a*b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA.1 i) hb
  · intro j
    calc ∑ i,(abs ((A*B) i j)) ≤ ∑ i,∑ k,(abs (A i k))*(abs (B k j)) := Finset.sum_le_sum fun i _ => by
          rw [mul_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _=∑ k,(abs (B k j))*∑ i,(abs (A i k)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ k,(abs (B k j))*a := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA.2 k) (abs_nonneg _)
      _ ≤ a*b := by rw [← Finset.sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hB.2 j) ha

theorem rc_add {X : Type*} [Fintype X] {A B : Matrix X X ℝ} {a b : ℝ} (hA : RC A a) (hB : RC B b) :
    RC (A+B) (a+b) := by
  constructor
  · intro i
    calc ∑ j,(abs ((A+B) i j)) ≤ ∑ j,((abs (A i j))+(abs (B i j))) := Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ a+b := by rw [Finset.sum_add_distrib]; exact add_le_add (hA.1 i) (hB.1 i)
  · intro j
    calc ∑ i,(abs ((A+B) i j)) ≤ ∑ i,((abs (A i j))+(abs (B i j))) := Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ ≤ a+b := by rw [Finset.sum_add_distrib]; exact add_le_add (hA.2 j) (hB.2 j)

theorem rc_smul {X : Type*} [Fintype X] {A : Matrix X X ℝ} {a : ℝ} (hA : RC A a) (c : ℝ) :
    RC (c • A) ((abs c)*a) := by
  constructor
  · intro i; simp only [smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.1 i) (abs_nonneg c)
  · intro j; simp only [smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.2 j) (abs_nonneg c)

theorem rc_neg {X : Type*} [Fintype X] {A : Matrix X X ℝ} {a : ℝ} (hA : RC A a) : RC (-A) a :=
  ⟨fun i => by simpa using hA.1 i,fun j => by simpa using hA.2 j⟩

theorem rc_sub {X : Type*} [Fintype X] {A B : Matrix X X ℝ} {a b : ℝ} (hA : RC A a) (hB : RC B b) :
    RC (A-B) (a+b) := by rw [sub_eq_add_neg]; exact rc_add hA (rc_neg hB)

theorem rc_transpose {X : Type*} [Fintype X] {A : Matrix X X ℝ} {a : ℝ} (hA : RC A a) : RC Aᵀ a :=
  ⟨fun i => by simpa using hA.2 i,fun j => by simpa using hA.1 j⟩

theorem rc_zero {X : Type*} [Fintype X] {a : ℝ} (ha : 0 ≤ a) : RC (0 : Matrix X X ℝ) a :=
  ⟨fun i => by simpa using ha,fun j => by simpa using ha⟩

theorem rc_one {X : Type*} [Fintype X] [DecidableEq X] : RC (1 : Matrix X X ℝ) 1 := by
  constructor
  · intro i; rw [Finset.sum_eq_single i (fun j _ hj => by simp [one_apply_ne' hj]) (by simp)]; simp
  · intro j; rw [Finset.sum_eq_single j (fun i _ hi => by simp [one_apply_ne hi]) (by simp)]; simp

theorem rc_blocks {A B C D : Matrix I I ℝ} {a b c d : ℝ} (hA : RC A a) (hB : RC B b) (hC : RC C c) (hD : RC D d) :
    RC (fromBlocks A B C D) (max (a+b) (c+d)+max (a+c) (b+d)) := by
  have ha : 0 ≤ a := rc_nonneg hA; have hb : 0 ≤ b := rc_nonneg hB
  have hc : 0 ≤ c := rc_nonneg hC; have hd : 0 ≤ d := rc_nonneg hD
  constructor
  · intro i
    rcases i with i|i
    · simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂]
      have := add_le_add (hA.1 i) (hB.1 i)
      have : a+b ≤ max (a+b) (c+d) := le_max_left _ _
      have : 0 ≤ max (a+c) (b+d) := le_max_of_le_left (by positivity)
      linarith
    · simp only [Fintype.sum_sum_type,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
      have := add_le_add (hC.1 i) (hD.1 i)
      have : c+d ≤ max (a+b) (c+d) := le_max_right _ _
      have : 0 ≤ max (a+c) (b+d) := le_max_of_le_left (by positivity)
      linarith
  · intro j
    rcases j with j|j
    · simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₁]
      have := add_le_add (hA.2 j) (hC.2 j)
      have : a+c ≤ max (a+c) (b+d) := le_max_left _ _
      have : 0 ≤ max (a+b) (c+d) := le_max_of_le_left (by positivity)
      linarith
    · simp only [Fintype.sum_sum_type,fromBlocks_apply₁₂,fromBlocks_apply₂₂]
      have := add_le_add (hB.2 j) (hD.2 j)
      have : b+d ≤ max (a+c) (b+d) := le_max_right _ _
      have : 0 ≤ max (a+b) (c+d) := le_max_of_le_left (by positivity)
      linarith

theorem rc_norm {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {r : ℝ} (hr : 0 ≤ r) (h : RC A r) :
    ‖A‖ ≤ r := by
  have := opn_schur A hr hr h.1 h.2
  rwa [Real.sqrt_mul_self hr] at this

theorem rc_decay (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) : RC W (Q*(2*(1+1/(t/2)))^3) :=
  ⟨fun l => row_exp_sum W hQ ht hW l,fun u => by
    have := row_exp_sum Wᵀ hQ ht (decay_transpose W hW) u; simpa using this⟩

/-- **The off-diagonal correction is bounded uniformly in the slab**: with `RC` bounds on the bare
root `Ω`, on `Ω^{-1}` and on the midpoint kernels, `H=\frac14((Ar-rA)W)` with `A=D\,\mathrm{phys}\,D`
has an explicit norm bound. -/
theorem hcorr_norm {ν : ℝ} {mE mO : Matrix I I ℝ} {aU ai F : ℝ} (hU : RC (bareRoot ν n M) aU)
    (hi : RC (bareRoot ν n M)⁻¹ ai) (hE : RC mE F) (hO : RC mO F) :
    let A := Dm (n:=n) (M:=M) ν*physM mE mO*Dm ν
    ‖(1/4:ℝ) • ((A*rotS-rotS*A)*Wm (n:=n) (M:=M) ν)‖ ≤
      (1/2)*((2*(aU+1))*(2*(4*F))*(2*(aU+1)))*4*(2*(2*ai)) := by
  intro A
  have h0 := rc_nonneg hU; have h1 := rc_nonneg hi; have h2 := rc_nonneg hE
  have r1 : RC (1 : Matrix I I ℝ) 1 := rc_one
  have z : ∀ {a : ℝ},0 ≤ a → RC (0 : Matrix I I ℝ) a := fun h => rc_zero h
  -- the blocks
  have hD : RC (Dm (n:=n) (M:=M) ν) (2*(aU+1)) := by
    have := rc_blocks hU (rc_zero (a:=0) le_rfl) (rc_zero (a:=0) le_rfl) r1
    refine rc_mono this ?_
    have : max (aU+0) (0+1) ≤ aU+1 := max_le (by linarith) (by linarith)
    linarith
  have hP : RC (physM mE mO) (2*(4*F)) := by
    have b1 := rc_smul hE (1/2:ℝ); have b2 := rc_smul (rc_transpose hE) (1/2:ℝ)
    have b3 := rc_neg (rc_smul (rc_add hO (rc_transpose hO)) (1/2:ℝ))
    have hh : |(1/2:ℝ)|=1/2 := by norm_num
    rw [hh] at b1 b2 b3
    have := rc_blocks (rc_zero (a:=0) le_rfl) b1 b2 b3
    refine rc_mono this ?_
    have e1 : max (0+1/2*F) (1/2*F+1/2*(F+F)) ≤ 4*F := max_le (by linarith) (by linarith)
    linarith
  have hW : RC (Wm (n:=n) (M:=M) ν) (2*(2*ai)) := by
    have := rc_blocks hi (rc_zero (a:=0) le_rfl) (rc_zero (a:=0) le_rfl) hi
    refine rc_mono this ?_
    have : max (ai+0) (0+ai) ≤ 2*ai := max_le (by linarith) (by linarith)
    linarith
  have hr : RC (rotS : Matrix J J ℝ) 4 := by
    have := rc_blocks (rc_zero (a:=0) le_rfl) (rc_neg r1) r1 (rc_zero (a:=0) le_rfl)
    refine rc_mono this ?_
    norm_num
  have hA : RC A ((2*(aU+1))*(2*(4*F))*(2*(aU+1))) :=
    rc_mul (rc_mul hD hP (by positivity) (by positivity)) hD (by positivity) (by positivity)
  have hX := rc_smul (rc_mul (rc_sub (rc_mul hA hr (by positivity) (by norm_num))
    (rc_mul hr hA (by norm_num) (by positivity))) hW (by positivity) (by positivity)) (1/4:ℝ)
  refine rc_norm (by positivity) (rc_mono hX ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  apply le_of_eq; ring

/-! ### Summing the error forms of the one-leg transport -/

theorem bil_smul_wdiag (c : ℝ) (ρ : I → ℝ) (y : J → ℝ) : bil (c • wdiag ρ) y y=c*wsum ρ y := by
  rw [bil_smul,← wsum_bil]

theorem bil_smul_dWE (c : ℝ) (U : Matrix I I ℝ) (ρ : I → ℝ) (y : J → ℝ) :
    bil (c • dWE U ρ) y y=c*wsum ρ (dmv U y) := by
  rw [bil_smul,← wsum_dW]

theorem wsum_mono' {ρ ρ' : I → ℝ} (h : ∀ l,ρ l ≤ ρ' l) (y : J → ℝ) : wsum ρ y ≤ wsum ρ' y := by
  unfold wsum
  exact add_le_add (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _))
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _))

theorem wsum_nonneg' {ρ : I → ℝ} (h : ∀ l,0 ≤ ρ l) (y : J → ℝ) : 0 ≤ wsum ρ y := by
  unfold wsum
  exact add_nonneg (sum_nonneg fun l _ => mul_nonneg (h l) (sq_nonneg _))
    (sum_nonneg fun l _ => mul_nonneg (h l) (sq_nonneg _))

theorem wsum_cmul (c : ℝ) (ρ : I → ℝ) (y : J → ℝ) : wsum (fun l => c*ρ l) y=c*wsum ρ y := by
  simp only [wsum,mul_assoc,← mul_sum]; ring

/-- The face weight `e^{-σd}` of the summary. -/
def faceWt (σ : ℝ) (l : I) : ℝ := Real.exp (-σ*faceDepth l)

theorem faceWt_nonneg (σ : ℝ) (l : I) : 0 ≤ faceWt σ l := (Real.exp_pos _).le

theorem exp_face_le {σ s : ℝ} (hσ : σ ≤ s) (l : I) : Real.exp (-s*faceDepth l) ≤ faceWt σ l := by
  unfold faceWt; have : (0:ℝ) ≤ faceDepth l := Nat.cast_nonneg _
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem depth_face_le {σ t : ℝ} (hσ : σ ≤ t/2) (l : I) : Real.exp (-(t/2)*depthR l) ≤ faceWt σ l := by
  have e : depthR l=(faceDepth l:ℝ) := rfl
  rw [e]; exact exp_face_le hσ l

theorem wsum_rhoF {σ t : ℝ} (hσ : σ ≤ t/2) (R : ℕ) (y : J → ℝ) :
    wsum (rhoF t R) y ≤ Real.exp (t*R)*wsum (faceWt σ) y := by
  rw [← wsum_cmul]; refine wsum_mono' (fun l => ?_) y
  unfold rhoF; exact mul_le_mul_of_nonneg_left (depth_face_le hσ l) (Real.exp_pos _).le

theorem wsum_rho0 {σ t : ℝ} (hσ : σ ≤ t/2) (y : J → ℝ) :
    wsum (rho0 t) y ≤ 2/t*wsum (fun _ => 1) y+(n+1)*wsum (faceWt σ) y := by
  rw [← wsum_cmul,← wsum_cmul,← wsum_add']; refine wsum_mono' (fun l => ?_) y
  unfold rho0
  have := mul_le_mul_of_nonneg_left (depth_face_le (n:=n) (M:=M) hσ l) (by positivity : (0:ℝ) ≤ n+1)
  linarith

theorem wsum_rhoR {σ t : ℝ} (hσ : σ ≤ t/2) (R : ℕ) (y : J → ℝ) :
    wsum (rhoR t R) y ≤ 2/t*wsum (fun _ => 1) y+(n+1)*Real.exp (t/2*R)*wsum (faceWt σ) y := by
  rw [← wsum_cmul,← wsum_cmul,← wsum_add']; refine wsum_mono' (fun l => ?_) y
  unfold rhoR
  have := mul_le_mul_of_nonneg_left (depth_face_le (n:=n) (M:=M) hσ l)
    (by positivity : (0:ℝ) ≤ (n+1)*Real.exp (t/2*R))
  linarith

theorem wsum_expf {σ s : ℝ} (hσ : σ ≤ s) (y : J → ℝ) :
    wsum (fun x => Real.exp (-s*faceDepth x)) y ≤ wsum (faceWt (n:=n) (M:=M) σ) y :=
  wsum_mono' (fun l => exp_face_le hσ l) y

end
end SlabHeat3D
