import SlabHeat3D.M4DirOff
import SlabHeat3D.M4GrLocH
import SlabHeat3D.M4GrShiftProp

/-!
# M4: the first moment of an exponentially local kernel in the slab normal distance

For the remainder `[F,Ω^{-1}]` of the off-diagonal removal (directional.tex, le:dir-transport and
(P2)) the coefficient difference of a midpoint kernel is the slab normal distance `|u-l|` times
`L/(2n)` (`mid_freeze`). For a kernel decaying exponentially in the torus distance, the slab
normal distance is at most the torus normal distance unless the torus distance exceeds the depth of
`l` (`normal_wrap`), so `∑_u|W_{lu}||u-l|≤Q(2/t+(n+1)e^{-tD/2})(2(1+2/t))³` at depth `D`
(`moment_bound`): bounded at depth `≳ log n`, the rest is the face band.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem zN_val' (x : Fin (n+1)) : (zN x).val=x.val := rfl

/-- **Wrap alternative**: the slab normal distance is at most the torus normal distance, unless the
torus distance exceeds the depth of the first layer. -/
theorem normal_wrap (a b : Fin (n+1)) :
    (|((b.val:ℤ))-a.val|) ≤ (zN (b-a)).valMinAbs.natAbs ∨ min a.val (n-a.val)<(zN (b-a)).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min,zN_val']
  have hv := fin_sub_val b a
  have hlt := (b-a).isLt
  have ha := a.isLt
  have hb := b.isLt
  rcases le_total (a.val) (b.val) with hab|hab
  · rw [abs_of_nonneg (by omega)]
    simp only [min_def]
    split_ifs at hv ⊢ <;> omega
  · rw [abs_of_nonpos (by omega)]
    simp only [min_def]
    split_ifs at hv ⊢ <;> omega

theorem xexp_le {t s : ℝ} (ht : 0<t) (hs : 0 ≤ s) : s*Real.exp (-t*s) ≤ 2/t*Real.exp (-(t/2)*s) := by
  have h := Real.add_one_le_exp (t/2*s)
  have e : Real.exp (-t*s)=Real.exp (-(t/2)*s)*Real.exp (-(t/2)*s) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hp : 0<Real.exp (-(t/2)*s) := Real.exp_pos _
  have k : s*Real.exp (-(t/2)*s) ≤ 2/t := by
    have : Real.exp (-(t/2)*s)*Real.exp (t/2*s)=1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [le_div_iff₀ ht]
    nlinarith
  nlinarith

/-- **First moment at depth `D`.** -/
theorem moment_bound (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) (l : I) :
    ∑ u,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ))) ≤
      Q*(2/t+(n+1)*Real.exp (-(t/2)*(min l.1.val (n-l.1.val):ℕ)))*(2*(1+1/(t/2)))^3 := by
  set D : ℝ := ((min l.1.val (n-l.1.val):ℕ):ℝ)
  have pt : ∀ u : I,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ))) ≤
      Q*(2/t+(n+1)*Real.exp (-(t/2)*D))*Real.exp (-(t/2)*torusSteps l u) := by
    intro u
    set s : ℝ := ((torusSteps l u:ℕ):ℝ)
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hse : s=((zN (u.1-l.1)).valMinAbs.natAbs:ℕ)+trd l u := torusSteps_eq l u
    have htr : (0:ℝ) ≤ trd l u := Nat.cast_nonneg _
    have hb : abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)) ≤ n+1 := by
      have h1 : ((u.1:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : u.1.val ≤ n)
      have h2 : ((l.1:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : l.1.val ≤ n)
      have h3 : (0:ℝ) ≤ ((u.1:ℕ):ℝ) := by positivity
      have h4 : (0:ℝ) ≤ ((l.1:ℕ):ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hWl := hW l u
    have hE := xexp_le ht hs0
    have ep : 0 ≤ Real.exp (-(t/2)*s) := (Real.exp_pos _).le
    rcases normal_wrap l.1 u.1 with h|h
    · have h' : abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)) ≤ s := by
        have := (Int.cast_le (R:=ℝ)).mpr h
        simp only [Int.cast_abs,Int.cast_sub,Int.cast_natCast] at this
        rw [hse]; linarith
      calc (abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ))) ≤ Q*Real.exp (-t*s)*s :=
            mul_le_mul hWl h' (abs_nonneg _) (by positivity)
        _=Q*(s*Real.exp (-t*s)) := by ring
        _ ≤ Q*(2/t*Real.exp (-(t/2)*s)) := mul_le_mul_of_nonneg_left hE hQ
        _ ≤ Q*(2/t+(n+1)*Real.exp (-(t/2)*D))*Real.exp (-(t/2)*s) := by
            have : 0 ≤ (n+1:ℝ)*Real.exp (-(t/2)*D) := by positivity
            nlinarith [mul_nonneg (mul_nonneg hQ this) ep]
    · have hD : D<s := by
        have : ((min l.1.val (n-l.1.val):ℕ):ℝ)<((zN (u.1-l.1)).valMinAbs.natAbs:ℕ) := by exact_mod_cast h
        rw [hse]; linarith
      have e2 : Real.exp (-t*s) ≤ Real.exp (-(t/2)*D)*Real.exp (-(t/2)*s) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      calc (abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ))) ≤ Q*Real.exp (-t*s)*(n+1) :=
            mul_le_mul hWl hb (abs_nonneg _) (by positivity)
        _ ≤ Q*(Real.exp (-(t/2)*D)*Real.exp (-(t/2)*s))*(n+1) := by gcongr
        _ ≤ Q*(2/t+(n+1)*Real.exp (-(t/2)*D))*Real.exp (-(t/2)*s) := by
            have : 0 ≤ 2/t*Real.exp (-(t/2)*s) := by positivity
            nlinarith [mul_nonneg hQ this]
  refine (sum_le_sum fun u _ => pt u).trans ?_
  rw [← mul_sum]
  have hsum := torus_exp_sum l (show 0<t/2 by positivity)
  have : 0 ≤ Q*(2/t+(n+1)*Real.exp (-(t/2)*D)) := by positivity
  exact mul_le_mul_of_nonneg_left hsum this

/-- **Weighted Schur bound**: for a nonnegative kernel, `∑A_{ab}|x_a||z_b|` is at most half the
row-weighted square of `x` plus half the column-weighted square of `z`. -/
theorem wschur {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) (hA : ∀ a b,0 ≤ A a b) (x : X → ℝ) (z : Y → ℝ) :
    ∑ a,∑ b,A a b*(abs (x a))*(abs (z b)) ≤ (1/2)*∑ a,(∑ b,A a b)*x a^2+(1/2)*∑ b,(∑ a,A a b)*z b^2 := by
  have pt : ∀ a b,A a b*(abs (x a))*(abs (z b)) ≤ (1/2)*(A a b*x a^2)+(1/2)*(A a b*z b^2) := by
    intro a b
    have h := two_mul_le_add_sq (abs (x a)) (abs (z b))
    rw [sq_abs,sq_abs] at h
    nlinarith [hA a b]
  calc ∑ a,∑ b,A a b*(abs (x a))*(abs (z b)) ≤ ∑ a,∑ b,((1/2)*(A a b*x a^2)+(1/2)*(A a b*z b^2)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => pt a b
    _=(1/2)*∑ a,(∑ b,A a b)*x a^2+(1/2)*∑ b,(∑ a,A a b)*z b^2 := by
        simp only [sum_add_distrib,← mul_sum,sum_mul]
        rw [sum_comm (f:=fun a b => A a b*z b^2)]

end
end SlabHeat3D
