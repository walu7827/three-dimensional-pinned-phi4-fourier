import SlabHeat3D.Bonded.ModeReal

/-! # M3, Lemma st-symbol: `N₃H = f(P) + V` in each transverse mode

Paper (proof of Lemma st-symbol): "On the column, `N_3H` is an even
convolution in the normal direction with multiplier `f(-2cosθ)` … Its
restriction to the slab differs from `f(P)` by an end-bounded matrix …
Summing over the transverse Fourier modes costs nothing but a smaller `s`,
and on layer matrices these differences satisfy (st-end)."

In the real mode `k` the column `N₃H` has the normal kernel
`c_k(m)=Re ∑_b κ(m;0,b) w_k(b)` (`modeKernel`), independent of the slab;
it is even and exponentially decaying. The real block of the slab `N₃H`
differs from `c_k(l-j)` by the end bound of `column_n3stiff` summed over
the transverse sites, and `c_k(l-j)` differs from the reflected
periodization `reflMat c_k` by `reflMat_end`. With `reflMat_cfc`,
`(N₃H)_k=f_k(P)+V_k` with `f_k(x)=F_k(arccos(-x/2))` and
`|V_k(l,j)|≤C(e^{-s(l+j)}+e^{-s(2n-l-j)})`, uniformly in the slab, the
period, the mode and small `ε`. Hence `H_k=modeMat_k+εf_k(P)+εV_k`.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Matrix Real
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "a" => slabDecayRate ν g
local notation "S" => stiffW ν g
local notation "G" => (slabGreenBound ν g+1)

theorem modeChar_norm (k x : Face M) : ‖modeChar k x‖=1 := by
  simp only [modeChar,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]

include hν hg he in
/-- `N₃H` on a slab is exponentially banded. -/
theorem n3Stiff_entry {n : ℕ} (hsm : ε*n3W ν g≤1/2) (i k : Site n M) :
    |n3Stiff n M ν g ε i k|≤3/ν^2*G*(2*S)*geomQ (a/2)*Real.exp (-(a/2)*slabDistance i k) := by
  have a0 := slab_decay_pos hν hg
  have S0 := stiffW_nonneg hν hg
  have G0 : 0≤G := by have := slab_green_bound_pos hν hg; linarith
  unfold n3Stiff
  rw [Matrix.mul_apply]
  have t := sum_le_geom (s:=univ) i (c:=3/ν^2*G*(2*S)*Real.exp (-(a/2)*slabDistance i k))
    (f:=fun j => SlabHeat3D.gibbsN3 n M ν g ε i j*exactStiffness n M ν g ε j k)
    (by positivity : 0<a/2) (by positivity) (fun j _ => by
      have h1 := n3_entry hν hg he i j
      have h2 := stiffness_entry hν hg he hsm j k
      have tri := slab_distance_triangle i j k
      have d1 := slab_distance_nonneg i j
      have d2 := slab_distance_nonneg j k
      rw [abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
      have ex : Real.exp (-a*slabDistance i j)*Real.exp (-a*slabDistance j k)≤
          Real.exp (-(a/2)*slabDistance i k)*Real.exp (-(a/2)*slabDistance i j) := by
        simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc 3/ν^2*G*Real.exp (-a*slabDistance i j)*(2*S*Real.exp (-a*slabDistance j k))
          = 3/ν^2*G*(2*S)*(Real.exp (-a*slabDistance i j)*Real.exp (-a*slabDistance j k)) := by ring
        _ ≤ 3/ν^2*G*(2*S)*(Real.exp (-(a/2)*slabDistance i k)*Real.exp (-(a/2)*slabDistance i j)) := by
            gcongr
        _ = _ := by ring)
  calc _ ≤ 3/ν^2*G*(2*S)*Real.exp (-(a/2)*slabDistance i k)*geomQ (a/2) := t
    _ = _ := by ring

/-- The constant of `|κ|`. -/
def kappaConst (ν g : ℝ) : ℝ :=
  productConst ν g+3/ν^2*(slabGreenBound ν g+1)*(2*stiffW ν g)*geomQ (slabDecayRate ν g/2)

include hν hg in
theorem productConst_nonneg : 0≤productConst ν g := by
  have := excessConst_nonneg hν hg; have := stiffW_nonneg hν hg; have := cc_nonneg hν hg
  have := slab_green_bound_pos hν hg; have := (slab_decay_pos hν hg).le
  have : 0 ≤ inverseConst ν g := by unfold inverseConst geomQ; positivity
  unfold productConst geomQ; positivity

include hν hg in
theorem kappaConst_nonneg : 0≤kappaConst ν g := by
  have := productConst_nonneg hν hg; have := stiffW_nonneg hν hg
  have := slab_green_bound_pos hν hg; have := (slab_decay_pos hν hg).le
  unfold kappaConst geomQ; positivity

theorem colSite_layer (c : ℕ) {z : ℤ} (hz : z.natAbs≤c) (x : Face M) :
    (((colSite c z x).1.val : ℕ) : ℤ)-(c : ℕ)=z := by
  have := colSite_val hz x; omega

include hν hg he in
/-- **The column `N₃H` decays**: `|κ|≤C e^{-a d/24}`, read on any centred column. -/
theorem famLim_n3_bound (hsm : ε*n3W ν g≤1/2) (c : ℕ) {z w : ℤ} (hz : z.natAbs≤c) (hw : w.natAbs≤c)
    (x y : Face M) :
    |famLim (n3StiffFam M ν g ε) z x w y|≤
      kappaConst ν g*Real.exp (-(a/24)*slabDistance (colSite c z x) (colSite c w y)) := by
  have a0 := slab_decay_pos hν hg
  have hF : EndComparable (n3StiffFam M ν g ε) (productConst ν g) (a/24) (a/6) :=
    n3StiffFam_comparable hν hg he hsm
  have P0 := productConst_nonneg hν hg
  have t := fam_slab_limit hF P0 (by positivity) (by positivity) (2*c) c (colSite c z x) (colSite c w y)
  rw [colSite_layer c hz,colSite_layer c hw] at t
  have b := n3Stiff_entry hν hg he hsm (colSite c z x) (colSite c w y)
  set D := slabDistance (colSite c z x) (colSite c w y)
  have d0 : 0≤D := slab_distance_nonneg _ _
  have e1 : Real.exp (-(a/6)*(depth (colSite c z x) : ℝ))≤1 :=
    Real.exp_le_one_iff.2 (by have : (0:ℝ)≤depth (colSite c z x) := Nat.cast_nonneg _; nlinarith)
  have e2 : Real.exp (-(a/2)*D)≤Real.exp (-(a/24)*D) := Real.exp_le_exp.2 (by nlinarith)
  have e3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg P0 (Real.exp_pos (-(a/24)*D)).le)
  have K0 : 0≤3/ν^2*G*(2*S)*geomQ (a/2) := by
    have := stiffW_nonneg hν hg; have := slab_green_bound_pos hν hg; unfold geomQ; positivity
  have e4 := mul_le_mul_of_nonneg_left e2 K0
  simp only [n3StiffFam] at t
  replace t : |famLim (n3StiffFam M ν g ε) z x w y-n3Stiff (2*c) M ν g ε (colSite c z x) (colSite c w y)|≤
    productConst ν g*Real.exp (-(a/24)*D)*Real.exp (-(a/6)*(depth (colSite c z x) : ℝ)) := t
  calc _ ≤ |famLim (n3StiffFam M ν g ε) z x w y-n3Stiff (2*c) M ν g ε (colSite c z x) (colSite c w y)|+
        |n3Stiff (2*c) M ν g ε (colSite c z x) (colSite c w y)| := by
        have := abs_add_le (famLim (n3StiffFam M ν g ε) z x w y-n3Stiff (2*c) M ν g ε (colSite c z x) (colSite c w y))
          (n3Stiff (2*c) M ν g ε (colSite c z x) (colSite c w y))
        rwa [sub_add_cancel] at this
    _ ≤ productConst ν g*Real.exp (-(a/24)*D)*1+3/ν^2*G*(2*S)*geomQ (a/2)*Real.exp (-(a/24)*D) := by
        exact add_le_add (t.trans e3) (b.trans e4)
    _ = _ := by unfold kappaConst; ring

/-- **The normal kernel of the column `N₃H` in the mode `k`.** -/
def modeKernel (M : ℕ) [NeZero M] (ν g ε : ℝ) (k : Face M) (m : ℤ) : ℝ :=
  (∑ b : Face M,(famLim (n3StiffFam M ν g ε) m 0 0 b : ℂ)*modeChar k b).re

theorem re_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (w : ι → ℂ) (hw : ∀ i,‖w i‖=1) :
    |(∑ i ∈ s,(f i : ℂ)*w i).re|≤∑ i ∈ s,|f i| := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- The decay constant of the mode kernel. -/
def modeKernelConst (ν g : ℝ) : ℝ := kappaConst ν g*(2*(1+2/(slabDecayRate ν g/24)))^3

include hν hg he in
/-- **The mode kernel decays**: `|c_k(m)|≤C e^{-a|m|/48}`. -/
theorem modeKernel_decay (hsm : ε*n3W ν g≤1/2) (k : Face M) (m : ℤ) :
    |modeKernel M ν g ε k m|≤modeKernelConst ν g*Real.exp (-(a/48)*|(m:ℝ)|) := by
  have a0 := slab_decay_pos hν hg
  have K0 := kappaConst_nonneg hν hg
  set c := m.natAbs
  refine (re_sum_le _ _ _ (modeChar_norm k)).trans ?_
  have hb (b : Face M) := famLim_n3_bound hν hg he hsm (M:=M) c (z:=m) (w:=0) le_rfl (by simp) 0 b
  refine (sum_le_sum fun b _ => hb b).trans ?_
  rw [← mul_sum]
  have l := layer_sum_rate (colSite c m (0 : Face M)) (colSite c 0 (0 : Face M)).1 (r:=a/24) (by positivity)
  have e (b : Face M) : colSite c 0 b=((colSite c 0 (0 : Face M)).1,b) := rfl
  simp only [← e] at l
  have gap : layerGap (colSite c m (0 : Face M)) (colSite c 0 (0 : Face M)).1=|(m:ℝ)| := by
    have v1 := colSite_val (le_refl c) (0 : Face M) (z:=m)
    have v2 : ((colSite c 0 (0 : Face M)).1.val : ℤ)=c := by simp [colSite]; omega
    have hx : ((colSite c 0 (0 : Face M)).1.val : ℤ)-(colSite c m (0 : Face M)).1.val=-m := by omega
    unfold layerGap
    rw [Nat.cast_natAbs,Int.cast_abs,hx]; push_cast; exact abs_neg _
  rw [gap] at l
  calc _ ≤ kappaConst ν g*(Real.exp (-(a/24)*|(m:ℝ)|/2)*(2*(1+2/(a/24)))^3) := mul_le_mul_of_nonneg_left l K0
    _ = _ := by unfold modeKernelConst; rw [show -(a/24)*|(m:ℝ)|/2=-(a/48)*|(m:ℝ)| by ring]; ring

include hν hg he in
/-- **The mode kernel is even.** -/
theorem modeKernel_even (hsm : ε*n3W ν g≤1/2) (k : Face M) (m : ℤ) :
    modeKernel M ν g ε k (-m)=modeKernel M ν g ε k m := by
  unfold modeKernel
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have := (column_n3stiff_kernel hν hg he hsm (M:=M) m 0 0 b).2
  simp only [sub_zero] at this
  rw [this]

/-- The constant of the slab-to-kernel difference. -/
def blockConst (ν g : ℝ) : ℝ := productConst ν g*(2*(1+2/(slabDecayRate ν g/24)))^3

include hν hg he in
/-- **The real block of the slab `N₃H` against the column kernel.** -/
theorem realBlock_kernel {n : ℕ} (hsm : ε*n3W ν g≤1/2) (k : Face M) (l j : Fin (n+1)) :
    |realBlock (n3Stiff n M ν g ε) k l j-modeKernel M ν g ε k ((l:ℤ)-j)|≤
      blockConst ν g*Real.exp (-(a/48)*|((l:ℤ)-j : ℝ)|)*
        Real.exp (-(a/6)*(depth ((l,0) : Site n M) : ℝ)) := by
  have a0 := slab_decay_pos hν hg
  have P0 := productConst_nonneg hν hg
  have hF : EndComparable (n3StiffFam M ν g ε) (productConst ν g) (a/24) (a/6) :=
    n3StiffFam_comparable hν hg he hsm
  have ker (b : Face M) : famLim (n3StiffFam M ν g ε) ((l:ℤ)-j) 0 0 b=famLim (n3StiffFam M ν g ε) l 0 j b :=
    ((column_n3stiff_kernel hν hg he hsm (M:=M) l 0 j b).1).symm
  have diff : realBlock (n3Stiff n M ν g ε) k l j-modeKernel M ν g ε k ((l:ℤ)-j)=
      (∑ b : Face M,((n3Stiff n M ν g ε (l,0) (j,b)-famLim (n3StiffFam M ν g ε) l 0 j b : ℝ) : ℂ)*
        modeChar k b).re := by
    unfold realBlock modeKernel modeBlock
    simp only [ker,← Complex.sub_re,← sum_sub_distrib,Complex.ofReal_sub,sub_mul]
  rw [diff]
  refine (re_sum_le _ _ _ (modeChar_norm k)).trans ?_
  have hb (b : Face M) : |n3Stiff n M ν g ε (l,0) (j,b)-famLim (n3StiffFam M ν g ε) l 0 j b|≤
      productConst ν g*Real.exp (-(a/6)*(depth ((l,0) : Site n M) : ℝ))*
        Real.exp (-(a/24)*slabDistance ((l,0) : Site n M) (j,b)) := by
    have t := fam_slab_limit hF P0 (by positivity) (by positivity) n 0 ((l,0) : Site n M) (j,b)
    simp only [Nat.cast_zero,sub_zero,n3StiffFam] at t
    rw [abs_sub_comm]
    calc _ ≤ _ := t
      _ = _ := by ring
  refine (sum_le_sum fun b _ => hb b).trans ?_
  rw [← mul_sum]
  have lr := layer_sum_rate ((l,0) : Site n M) j (r:=a/24) (by positivity)
  have gap : layerGap ((l,0) : Site n M) j=|((l:ℤ)-j : ℝ)| := by
    unfold layerGap; rw [Nat.cast_natAbs,Int.cast_abs,abs_sub_comm]; push_cast; rfl
  rw [gap] at lr
  have D0 : 0≤productConst ν g*Real.exp (-(a/6)*(depth ((l,0) : Site n M) : ℝ)) := by positivity
  calc _ ≤ productConst ν g*Real.exp (-(a/6)*(depth ((l,0) : Site n M) : ℝ))*
        (Real.exp (-(a/24)*|((l:ℤ)-j : ℝ)|/2)*(2*(1+2/(a/24)))^3) := mul_le_mul_of_nonneg_left lr D0
    _ = _ := by unfold blockConst; rw [show -(a/24)*|((l:ℤ)-j : ℝ)|/2=-(a/48)*|((l:ℤ)-j : ℝ)| by ring]; ring

/-- The end form `e^{-s(l+j)}+e^{-s(2n-l-j)}`. -/
def endForm (s : ℝ) (n : ℕ) (l j : ℕ) : ℝ := Real.exp (-s*((l:ℝ)+j))+Real.exp (-s*(2*(n:ℝ)-l-j))

theorem banded_depth_end {s : ℝ} (hs : 0≤s) {n : ℕ} (l j : Fin (n+1)) :
    Real.exp (-(s/48)*|((l:ℤ)-j : ℝ)|)*Real.exp (-(s/6)*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ))≤
      endForm (s/96) n l j := by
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

/-- The constant of `V_k`. -/
def modeVConst (ν g : ℝ) : ℝ :=
  blockConst ν g+2*modeKernelConst ν g*Real.exp (slabDecayRate ν g/48)*geomZ (slabDecayRate ν g/48)

include hν hg he in
/-- **Lemma st-symbol in a mode: `(N₃H)_k=R_k+V_k`**, `R_k` the reflected
periodization of the column kernel and `V_k` end-bounded. -/
theorem n3Stiff_mode_end {n : ℕ} (hsm : ε*n3W ν g≤1/2) (k : Face M) (l j : Fin (n+1)) :
    |realBlock (n3Stiff n M ν g ε) k l j-reflMat (modeKernel M ν g ε k) (n+1) l j|≤
      modeVConst ν g*endForm (a/96) n l j := by
  have a0 := slab_decay_pos hν hg
  have h1 := realBlock_kernel hν hg he hsm k l j
  have K0 : 0≤modeKernelConst ν g := by
    have := kappaConst_nonneg hν hg; unfold modeKernelConst; positivity
  have h2 := reflMat_end (N:=n+1) (c:=modeKernel M ν g ε k) (by positivity : 0<a/48) K0
    (modeKernel_decay hν hg he hsm k) l j
  have B0 : 0≤blockConst ν g := by have := productConst_nonneg hν hg; unfold blockConst; positivity
  have e1 := banded_depth_end a0.le l j
  have dep : (depth ((l,0) : Site n M) : ℝ)=((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ) := rfl
  rw [dep] at h1
  have e2 : Real.exp (-(a/48)*(((l:ℕ):ℝ)+(j:ℕ)))+Real.exp (-(a/48)*(2*(((n+1:ℕ):ℝ)-1)-(l:ℕ)-(j:ℕ)))≤
      endForm (a/96) n l j := by
    unfold endForm
    have hl := l.isLt; have hj := j.isLt
    have : ((l:ℕ):ℝ)+(j:ℕ)≤2*(n:ℝ) := by
      have : (l:ℕ)+(j:ℕ)≤2*n := by omega
      exact_mod_cast this
    have l0 : (0:ℝ)≤(l:ℕ) := Nat.cast_nonneg _
    have j0 : (0:ℝ)≤(j:ℕ) := Nat.cast_nonneg _
    push_cast
    exact add_le_add (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))
  have gz : 0≤geomZ (a/48) := tsum_nonneg fun _ => (Real.exp_pos _).le
  have q1 : blockConst ν g*Real.exp (-(a/48)*|((l:ℤ)-j : ℝ)|)*
      Real.exp (-(a/6)*((min (l:ℕ) (n-(l:ℕ)) : ℕ) : ℝ))≤blockConst ν g*endForm (a/96) n l j := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e1 B0
  have q2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0≤2*modeKernelConst ν g*Real.exp (a/48)*geomZ (a/48))
  have tri := abs_sub_le (realBlock (n3Stiff n M ν g ε) k l j) (modeKernel M ν g ε k ((l:ℤ)-j))
    (reflMat (modeKernel M ν g ε k) (n+1) l j)
  rw [abs_sub_comm (modeKernel M ν g ε k _)] at tri
  have cast : ((l : Fin (n+1)) : ℤ)=(((l:ℕ) : ℤ)) := rfl
  calc _ ≤ _ := tri
    _ ≤ blockConst ν g*endForm (a/96) n l j+
        2*modeKernelConst ν g*Real.exp (a/48)*geomZ (a/48)*endForm (a/96) n l j :=
        add_le_add (h1.trans q1) (h2.trans q2)
    _ = _ := by unfold modeVConst; ring

/-- The mode symbol `f_k(x)=F_k(arccos(-x/2))`. -/
def modeSymbol (M : ℕ) [NeZero M] (ν g ε : ℝ) (k : Face M) (x : ℝ) : ℝ :=
  symbolOf (modeKernel M ν g ε k) (Real.arccos (-x/2))

include hν hg he in
theorem modeKernel_summable (hsm : ε*n3W ν g≤1/2) (k : Face M) :
    Summable (fun m => |modeKernel M ν g ε k m|) := by
  have a0 := slab_decay_pos hν hg
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (modeKernel_decay hν hg he hsm k)
    ((summable_exp_abs (by positivity : 0<a/48)).mul_left _)

include hν hg he in
/-- **The reflected column kernel is `f_k(P)`.** -/
theorem reflMat_modeSymbol {n : ℕ} (hsm : ε*n3W ν g≤1/2) (k : Face M) :
    reflMat (modeKernel M ν g ε k) (n+1)=cfc (modeSymbol M ν g ε k) (pathMatrix (n+1)) := by
  refine reflMat_cfc (modeKernel_summable hν hg he hsm k) (modeKernel_even hν hg he hsm k) fun q => ?_
  unfold modeSymbol pathEig
  congr 1
  rw [show -(-2*Real.cos (cosAngle (n+1) q))/2=Real.cos (cosAngle (n+1) q) by ring]
  exact Real.arccos_cos (cosAngle_mem q).1 (cosAngle_mem q).2.le

/-- `V_k=(N₃H)_k-f_k(P)`. -/
def modeV (n M : ℕ) [NeZero M] (ν g ε : ℝ) (k : Face M) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  realBlock (n3Stiff n M ν g ε) k-cfc (modeSymbol M ν g ε k) (pathMatrix (n+1))

include hν hg he in
/-- **Lemma st-symbol, the decomposition in each real mode**:
`H_k=modeMat_k+ε f_k(P)+ε V_k` with `f_k` the column symbol (independent
of the slab) and `|V_k(l,j)|≤C(e^{-s(l+j)}+e^{-s(2n-l-j)})`, `s=a/96`,
uniformly in the slab, the period, the mode and `0≤ε` small. -/
theorem stiffness_mode_symbol {n : ℕ} (hsm : ε*n3W ν g≤1/2) (k : Face M) :
    realBlock (exactStiffness n M ν g ε) k=
        modeMat n ν g k+ε • cfc (modeSymbol M ν g ε k) (pathMatrix (n+1))+ε • modeV n M ν g ε k ∧
      ∀ l j : Fin (n+1),|modeV n M ν g ε k l j|≤modeVConst ν g*endForm (slabDecayRate ν g/96) n l j := by
  refine ⟨?_,fun l j => ?_⟩
  · rw [stiffness_realBlock hν hg he k,add_assoc,← smul_add]
    unfold modeV; congr 2; abel
  · have := n3Stiff_mode_end hν hg he hsm k l j
    rw [reflMat_modeSymbol hν hg he hsm k] at this
    exact this

end
end SlabHeat3D.Bonded
