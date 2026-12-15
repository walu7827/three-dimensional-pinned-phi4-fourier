import SlabHeat3D.Bonded.EpsCompare

/-! # M3, Lemma st-symbol: the mode reduction for any end-comparable family

Paper (proof of Lemma st-symbol): "Its restriction to the slab differs
from `f(P)` by an end-bounded matrix with end-bounded derivative, because
`P` is the even extension by half a lattice step at each end followed by
periodization with period `2N`; the two reflected images and the far
periodic images are controlled by the exponential tail of the
convolution."

`ModeSymbol` ran this argument for `N₃H`. Here it is run for any family
`F` which is end-comparable with its column (constant `C`), exponentially
banded (constant `B`), and whose column limit is a normal convolution
kernel. The bound is linear in `C` and `B`, so for the `ε`-change of `N₃H`
(`dn3Fam`, both constants `O(ε)`) it gives the end-bounded derivative.
-/

namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

/-- The normal kernel of a column family in the real mode `k`. -/
def famKernel (F : SiteFamily M) (k : Face M) (m : ℤ) : ℝ :=
  (∑ b : Face M,(famLim F m 0 0 b : ℂ)*modeChar k b).re

/-- The constant of the generic mode bound. -/
def genQ (s : ℝ) : ℝ := (2*(1+2/s))^3

variable {F : SiteFamily M} {C B s : ℝ} (hF : EndComparable F C s s) (hC : 0≤C) (hB : 0≤B) (hs : 0<s)
  (hent : ∀ n (i k : Site n M),|F n i k|≤B*Real.exp (-s*slabDistance i k))
  (hker : ∀ z (x : Face M) w y,famLim F z x w y=famLim F (z-w) x 0 y)
  (heven : ∀ m (y : Face M),famLim F (-m) 0 0 y=famLim F m 0 0 y)

include hF hC hB hs hent in
theorem gen_famLim_bound (c : ℕ) {z w : ℤ} (hz : z.natAbs≤c) (hw : w.natAbs≤c) (x y : Face M) :
    |famLim F z x w y|≤(C+B)*Real.exp (-s*slabDistance (colSite c z x) (colSite c w y)) := by
  have t := fam_slab_limit hF hC hs.le hs (2*c) c (colSite c z x) (colSite c w y)
  rw [colSite_layer c hz,colSite_layer c hw] at t
  have b := hent (2*c) (colSite c z x) (colSite c w y)
  set D := slabDistance (colSite c z x) (colSite c w y)
  have e1 : Real.exp (-s*(depth (colSite c z x) : ℝ))≤1 :=
    Real.exp_le_one_iff.2 (by have : (0:ℝ)≤depth (colSite c z x) := Nat.cast_nonneg _; nlinarith)
  have e3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hC (Real.exp_pos (-s*D)).le)
  calc _ ≤ |famLim F z x w y-F (2*c) (colSite c z x) (colSite c w y)|+|F (2*c) (colSite c z x) (colSite c w y)| := by
        have := abs_add_le (famLim F z x w y-F (2*c) (colSite c z x) (colSite c w y)) (F (2*c) (colSite c z x) (colSite c w y))
        rwa [sub_add_cancel] at this
    _ ≤ C*Real.exp (-s*D)*1+B*Real.exp (-s*D) := add_le_add (t.trans e3) b
    _ = _ := by ring

include hF hC hB hs hent in
theorem famKernel_decay (k : Face M) (m : ℤ) :
    |famKernel F k m|≤(C+B)*genQ s*Real.exp (-(s/2)*|(m:ℝ)|) := by
  set c := m.natAbs
  refine (re_sum_le _ _ _ (modeChar_norm k)).trans ?_
  have hb (y : Face M) := gen_famLim_bound hF hC hB hs hent c (z:=m) (w:=0) le_rfl (by simp) 0 y
  refine (sum_le_sum fun y _ => hb y).trans ?_
  rw [← mul_sum]
  have l := layer_sum_rate (colSite c m (0 : Face M)) (colSite c 0 (0 : Face M)).1 (r:=s) hs
  have e (y : Face M) : colSite c 0 y=((colSite c 0 (0 : Face M)).1,y) := rfl
  simp only [← e] at l
  have gap : layerGap (colSite c m (0 : Face M)) (colSite c 0 (0 : Face M)).1=|(m:ℝ)| := by
    have v1 := colSite_val (le_refl c) (0 : Face M) (z:=m)
    have v2 : ((colSite c 0 (0 : Face M)).1.val : ℤ)=c := by simp [colSite]; omega
    have hx : ((colSite c 0 (0 : Face M)).1.val : ℤ)-(colSite c m (0 : Face M)).1.val=-m := by omega
    unfold layerGap
    rw [Nat.cast_natAbs,Int.cast_abs,hx]; push_cast; exact abs_neg _
  rw [gap] at l
  calc _ ≤ (C+B)*(Real.exp (-s*|(m:ℝ)|/2)*(2*(1+2/s))^3) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by unfold genQ; rw [show -s*|(m:ℝ)|/2=-(s/2)*|(m:ℝ)| by ring]; ring

include heven in
theorem famKernel_even (k : Face M) (m : ℤ) : famKernel F k (-m)=famKernel F k m := by
  unfold famKernel; simp only [heven]

include hs in
theorem famKernel_summable' {K : ℝ} (hdec : ∀ m,|famKernel F (k : Face M) m|≤K*Real.exp (-(s/2)*|(m:ℝ)|)) :
    Summable (fun m => |famKernel F k m|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdec ((summable_exp_abs (by positivity : 0<s/2)).mul_left _)

include hF hC hs hker in
theorem gen_realBlock_kernel {n : ℕ} (k : Face M) (l j : Fin (n+1)) :
    |realBlock (F n) k l j-famKernel F k ((l:ℤ)-j)|≤
      C*genQ s*Real.exp (-(s/2)*|((l:ℤ)-j : ℝ)|)*Real.exp (-s*(depth ((l,0) : Site n M) : ℝ)) := by
  have ker (y : Face M) : famLim F ((l:ℤ)-j) 0 0 y=famLim F l 0 j y := (hker l 0 j y).symm
  have diff : realBlock (F n) k l j-famKernel F k ((l:ℤ)-j)=
      (∑ y : Face M,((F n (l,0) (j,y)-famLim F l 0 j y : ℝ) : ℂ)*modeChar k y).re := by
    unfold realBlock famKernel modeBlock
    simp only [ker,← Complex.sub_re,← sum_sub_distrib,Complex.ofReal_sub,sub_mul]
  rw [diff]
  refine (re_sum_le _ _ _ (modeChar_norm k)).trans ?_
  have hb (y : Face M) : |F n (l,0) (j,y)-famLim F l 0 j y|≤
      C*Real.exp (-s*(depth ((l,0) : Site n M) : ℝ))*Real.exp (-s*slabDistance ((l,0) : Site n M) (j,y)) := by
    have t := fam_slab_limit hF hC hs.le hs n 0 ((l,0) : Site n M) (j,y)
    simp only [Nat.cast_zero,sub_zero] at t
    rw [abs_sub_comm]
    calc _ ≤ _ := t
      _ = _ := by ring
  refine (sum_le_sum fun y _ => hb y).trans ?_
  rw [← mul_sum]
  have lr := layer_sum_rate ((l,0) : Site n M) j (r:=s) hs
  have gap : layerGap ((l,0) : Site n M) j=|((l:ℤ)-j : ℝ)| := by
    unfold layerGap; rw [Nat.cast_natAbs,Int.cast_abs,abs_sub_comm]; push_cast; rfl
  rw [gap] at lr
  have D0 : 0≤C*Real.exp (-s*(depth ((l,0) : Site n M) : ℝ)) := by positivity
  calc _ ≤ C*Real.exp (-s*(depth ((l,0) : Site n M) : ℝ))*
        (Real.exp (-s*|((l:ℤ)-j : ℝ)|/2)*(2*(1+2/s))^3) := mul_le_mul_of_nonneg_left lr D0
    _ = _ := by unfold genQ; rw [show -s*|((l:ℤ)-j : ℝ)|/2=-(s/2)*|((l:ℤ)-j : ℝ)| by ring]; ring

theorem banded_depth_end' {t : ℝ} (ht : 0≤t) {n : ℕ} (l j : Fin (n+1)) :
    Real.exp (-t*|((l:ℤ)-j : ℝ)|)*Real.exp (-t*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ))≤endForm (t/2) n l j := by
  unfold endForm
  rw [← Real.exp_add]
  have hl := l.isLt; have hj := j.isLt
  have ab : (((l:ℕ):ℝ)-((j:ℕ):ℝ))≤|((l:ℤ)-j : ℝ)| := by push_cast; exact le_abs_self _
  have ab' : -(((l:ℕ):ℝ)-((j:ℕ):ℝ))≤|((l:ℤ)-j : ℝ)| := by push_cast; exact neg_le_abs _
  rcases le_total (l:ℕ) (n-(l:ℕ)) with h|h
  · rw [min_eq_left h]
    refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have : (0:ℝ)≤(l:ℕ) := Nat.cast_nonneg _
    nlinarith
  · rw [min_eq_right h]
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    have e : (((n-(l:ℕ) : ℕ)) : ℝ)=(n:ℝ)-(l:ℕ) := by rw [Nat.cast_sub (by omega)]
    rw [e]
    have : ((l:ℕ):ℝ)≤n := by exact_mod_cast (by omega : (l:ℕ)≤n)
    nlinarith

/-- The constant of the generic mode bound. -/
def genVConst (C B s : ℝ) : ℝ :=
  C*genQ s+2*((C+B)*genQ s)*Real.exp (s/2)*geomZ (s/2)

include hF hC hB hs hent hker in
/-- **The mode reduction for an end-comparable family**: the real block
differs from the reflected periodization of the column kernel by
`genVConst·(e^{-s(l+j)/4}+e^{-s(2n-l-j)/4})`. -/
theorem gen_mode_end {n : ℕ} (k : Face M) (l j : Fin (n+1)) :
    |realBlock (F n) k l j-reflMat (famKernel F k) (n+1) l j|≤genVConst C B s*endForm (s/4) n l j := by
  have h1 := gen_realBlock_kernel hF hC hs hker k l j
  have Q0 : 0≤genQ s := by unfold genQ; positivity
  have K0 : 0≤(C+B)*genQ s := by positivity
  have h2 := reflMat_end (N:=n+1) (c:=famKernel F k) (by positivity : 0<s/2) K0
    (famKernel_decay hF hC hB hs hent k) l j
  have e1 := banded_depth_end' (t:=s/2) (by positivity) l j
  have dep : (depth ((l,0) : Site n M) : ℝ)=((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ) := rfl
  rw [dep] at h1
  have d0 : (0:ℝ)≤((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e0 : Real.exp (-s*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ))≤Real.exp (-(s/2)*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-(s/2)*(((l:ℕ):ℝ)+(j:ℕ)))+Real.exp (-(s/2)*(2*(((n+1:ℕ):ℝ)-1)-(l:ℕ)-(j:ℕ)))≤
      endForm (s/4) n l j := by
    unfold endForm
    have hl := l.isLt; have hj := j.isLt
    have : ((l:ℕ):ℝ)+(j:ℕ)≤2*(n:ℝ) := by
      have : (l:ℕ)+(j:ℕ)≤2*n := by omega
      exact_mod_cast this
    have l0 : (0:ℝ)≤(l:ℕ) := Nat.cast_nonneg _
    have j0 : (0:ℝ)≤(j:ℕ) := Nat.cast_nonneg _
    push_cast
    exact add_le_add (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))
  have gz : 0≤geomZ (s/2) := tsum_nonneg fun _ => (Real.exp_pos _).le
  have q1 : C*genQ s*Real.exp (-(s/2)*|((l:ℤ)-j : ℝ)|)*Real.exp (-s*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ))≤
      C*genQ s*endForm (s/4) n l j := by
    rw [show s/2/2=s/4 by ring] at e1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ e1) (by positivity)
    exact mul_le_mul_of_nonneg_left e0 (Real.exp_pos _).le
  have q2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0≤2*((C+B)*genQ s)*Real.exp (s/2)*geomZ (s/2))
  have tri := abs_sub_le (realBlock (F n) k l j) (famKernel F k ((l:ℤ)-j)) (reflMat (famKernel F k) (n+1) l j)
  rw [abs_sub_comm (famKernel F k _)] at tri
  calc _ ≤ _ := tri
    _ ≤ C*genQ s*endForm (s/4) n l j+2*((C+B)*genQ s)*Real.exp (s/2)*geomZ (s/2)*endForm (s/4) n l j :=
        add_le_add (h1.trans q1) (h2.trans q2)
    _ = _ := by unfold genVConst; ring

end
end SlabHeat3D.Bonded
