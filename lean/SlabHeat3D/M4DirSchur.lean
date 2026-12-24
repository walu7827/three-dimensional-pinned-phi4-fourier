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

/-- The depth of a layer. -/
def depthR (l : I) : ℝ := ((min l.1.val (n-l.1.val):ℕ):ℝ)

theorem depth_shift {R : ℕ} (l u : I) (h : (|((u.1:ℕ):ℤ)-((l.1:ℕ):ℤ)|) ≤ R) : depthR l-R ≤ depthR u := by
  unfold depthR
  have hu := u.1.isLt; have hl := l.1.isLt
  rw [abs_le] at h
  have key : min l.1.val (n-l.1.val) ≤ min u.1.val (n-u.1.val)+R := by
    simp only [min_def]; split_ifs <;> omega
  have : ((min l.1.val (n-l.1.val):ℕ):ℝ) ≤ ((min u.1.val (n-u.1.val)+R:ℕ):ℝ) := by exact_mod_cast key
  rw [Nat.cast_add] at this; linarith

/-- The face weight `ρ_0(l)=2/t+(n+1)e^{-(t/2)d(l)}` of the moment bound. -/
def rho0 (t : ℝ) (l : I) : ℝ := 2/t+(n+1)*Real.exp (-(t/2)*depthR l)

theorem rho0_nonneg {t : ℝ} (ht : 0<t) (l : I) : 0 ≤ rho0 t l := by unfold rho0; positivity

/-- Row and column moments of an exponentially local kernel. -/
theorem moment_row (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) (v : I) :
    ∑ u,(abs (W v u))*(abs (((u.1:ℕ):ℝ)-((v.1:ℕ):ℝ))) ≤ Q*(2*(1+1/(t/2)))^3*rho0 t v := by
  have := moment_bound W hQ ht hW v
  unfold rho0 depthR; linarith [this]

theorem moment_col (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) (v : I) :
    ∑ u,(abs (W u v))*(abs (((u.1:ℕ):ℝ)-((v.1:ℕ):ℝ))) ≤ Q*(2*(1+1/(t/2)))^3*rho0 t v := by
  have hWt : ∀ i j,|Wᵀ i j| ≤ Q*Real.exp (-t*torusSteps i j) := fun i j => by
    rw [transpose_apply,torusSteps_symm]; exact hW j i
  have := moment_row Wᵀ hQ ht hWt v
  simpa [transpose_apply] using this

/-- Shifting the face weight by at most `R` layers. -/
theorem rho0_shift {t : ℝ} (ht : 0<t) {R : ℕ} (l u : I) (h : (|((u.1:ℕ):ℤ)-((l.1:ℕ):ℤ)|) ≤ R) :
    rho0 t u ≤ 2/t+(n+1)*Real.exp (t/2*R)*Real.exp (-(t/2)*depthR l) := by
  unfold rho0
  have hd := depth_shift l u h
  have : Real.exp (-(t/2)*depthR u) ≤ Real.exp (t/2*R)*Real.exp (-(t/2)*depthR l) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hn : (0:ℝ) ≤ n+1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hn]

/-- The shifted face weight. -/
def rhoR (t : ℝ) (R : ℕ) (l : I) : ℝ := 2/t+(n+1)*Real.exp (t/2*R)*Real.exp (-(t/2)*depthR l)

theorem rho0_le_rhoR {t : ℝ} (ht : 0<t) (R : ℕ) (l : I) : rho0 t l ≤ rhoR t R l := by
  unfold rho0 rhoR
  have : 1 ≤ Real.exp (t/2*R) := Real.one_le_exp (by positivity)
  have : 0 ≤ (n+1:ℝ)*Real.exp (-(t/2)*depthR l) := by positivity
  nlinarith

/-- A sum against nonnegative weights supported within `R` layers of `l` sees only `g` there. -/
theorem prof_gen {R : ℕ} (l : I) (a g : I → ℝ) (ha : ∀ u,0 ≤ a u)
    (hs : ∀ u : I,(R:ℤ)<(|((u.1:ℕ):ℤ)-((l.1:ℕ):ℤ)|) → a u=0) {F1 G : ℝ} (hF : ∑ u,a u ≤ F1) (hG0 : 0 ≤ G)
    (hg : ∀ u : I,(|((u.1:ℕ):ℤ)-((l.1:ℕ):ℤ)|) ≤ R → g u ≤ G) :
    ∑ u,a u*g u ≤ F1*G := by
  have pt : ∀ u : I,a u*g u ≤ a u*G := by
    intro u
    by_cases h : (|((u.1:ℕ):ℤ)-((l.1:ℕ):ℤ)|) ≤ R
    · exact mul_le_mul_of_nonneg_left (hg u h) (ha u)
    · rw [hs u (not_le.mp h),zero_mul,zero_mul]
  have h1 : ∑ u,a u*g u ≤ ∑ u,a u*G := sum_le_sum fun u _ => pt u
  have h2 : ∑ u,a u*G=(∑ u,a u)*G := by rw [sum_mul]
  have h3 : (∑ u,a u)*G ≤ F1*G := mul_le_mul_of_nonneg_right hF hG0
  linarith

/-- The weighted Schur bound with given row and column bounds. -/
theorem wschur_le {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) (hA : ∀ a b,0 ≤ A a b)
    (r : X → ℝ) (c : Y → ℝ) (hr : ∀ a,∑ b,A a b ≤ r a) (hc : ∀ b,∑ a,A a b ≤ c b) (x : X → ℝ) (z : Y → ℝ) :
    ∑ a,∑ b,A a b*(abs (x a))*(abs (z b)) ≤ (1/2)*∑ a,r a*x a^2+(1/2)*∑ b,c b*z b^2 := by
  refine (wschur A hA x z).trans ?_
  have h1 : ∑ a,(∑ b,A a b)*x a^2 ≤ ∑ a,r a*x a^2 :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hr a) (sq_nonneg _)
  have h2 : ∑ b,(∑ a,A a b)*z b^2 ≤ ∑ b,c b*z b^2 :=
    sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hc b) (sq_nonneg _)
  linarith

/-- **Freezing in quadratic form** (directional.tex, le:dir-transport with (P2), and le:gr-loc):
for a kernel `W` exponentially local in the torus distance and a midpoint kernel of range `R` with
`L`-Lipschitz coefficient, the error of freezing the coefficient at the midpoint, paired with
`x` and `z`, is at most `L/(2n)·F_1Q_c` times the `ρ_R`-weighted squares, where
`ρ_R(l)=2/t+(n+1)e^{tR/2}e^{-td(l)/2}`: bounded weight in the interior and the face band. -/
theorem freeze_form (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) {F1 : ℝ}
    (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1) (x z : I → ℝ) :
    |∑ l,∑ l',x l*((W*midK n c f-midK n c f*W) l l'-
        c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*(W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l')*z l'| ≤
      L/(2*n)*(F1*(Q*(2*(1+1/(t/2)))^3))*(∑ l,rhoR t R l*x l^2+∑ l,rhoR t R l*z l^2) := by
  set Qc := Q*(2*(1+1/(t/2)))^3
  have hQc : 0 ≤ Qc := by positivity
  have hF0 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hF (Classical.arbitrary I))
  have hLn : 0 ≤ L/(2*n) := by positivity
  set A : I → I → ℝ := fun l l' => ∑ u,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))
  set B : I → I → ℝ := fun l l' => ∑ u,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l'))
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => sum_nonneg fun u _ => by positivity
  have hB0 : ∀ l l',0 ≤ B l l' := fun l l' => sum_nonneg fun u _ => by positivity
  have hr0 : ∀ l : I,0 ≤ rhoR t R l := fun l => (rho0_nonneg ht l).trans (rho0_le_rhoR ht R l)
  -- row and column bounds
  have Arow : ∀ l,∑ l',A l l' ≤ F1*Qc*rhoR t R l := by
    intro l
    simp only [A]; rw [sum_comm]
    have : ∀ u : I,∑ l' : I,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2))) ≤
        (abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*F1 := by
      intro u; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF u) (by positivity)
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [← sum_mul]
    have hm := moment_row W hQ ht hW l
    have := rho0_le_rhoR ht R l
    calc (∑ u,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ))))*F1 ≤ Qc*rho0 t l*F1 :=
          mul_le_mul_of_nonneg_right hm hF0
      _ ≤ Qc*rhoR t R l*F1 := by gcongr
      _=F1*Qc*rhoR t R l := by ring
  have Acol : ∀ l',∑ l,A l l' ≤ F1*(Qc*rhoR t R l') := by
    intro l'
    simp only [A]; rw [sum_comm]
    have : ∀ u : I,∑ l : I,(abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2))) ≤
        (abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))*(Qc*rho0 t u) := by
      intro u; rw [← sum_mul,mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := moment_col W hQ ht hW u
      simpa only [abs_sub_comm] using this
    refine (sum_le_sum fun u _ => this u).trans ?_
    refine prof_gen (R:=R) l' _ _ (fun u => abs_nonneg _) (fun u hu => by rw [hf _ _ hu,abs_zero]) (hF' l')
      (mul_nonneg hQc (hr0 l')) (fun u hu => ?_)
    exact mul_le_mul_of_nonneg_left (rho0_shift ht l' u hu) hQc
  have Brow : ∀ l,∑ l',B l l' ≤ F1*(Qc*rhoR t R l) := by
    intro l
    simp only [B]; rw [sum_comm]
    have : ∀ u : I,∑ l' : I,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l')) ≤
        (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(Qc*rho0 t u) := by
      intro u
      have e : ∀ l' : I,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l'))=
          (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*((abs (W u l'))*(abs (((l'.1:ℕ):ℝ)-((u.1:ℕ):ℝ)))) := by
        intro l'; rw [abs_sub_comm]; ring
      simp only [e]; rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment_row W hQ ht hW u) (abs_nonneg _)
    refine (sum_le_sum fun u _ => this u).trans ?_
    refine prof_gen (R:=R) l _ _ (fun u => abs_nonneg _) (fun u hu => ?_) (hF l) (mul_nonneg hQc (hr0 l)) (fun u hu => ?_)
    · rw [hf _ _ (by rw [abs_sub_comm]; exact hu),abs_zero]
    · exact mul_le_mul_of_nonneg_left (rho0_shift ht l u hu) hQc
  have Bcol : ∀ l',∑ l,B l l' ≤ F1*Qc*rhoR t R l' := by
    intro l'
    simp only [B]; rw [sum_comm]
    have : ∀ u : I,∑ l : I,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l')) ≤
        F1*((abs (W u l'))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))) := by
      intro u
      rw [← sum_mul,← sum_mul]
      have := hF' u
      have h0 : 0 ≤ (abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l')) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h0]
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [← mul_sum]
    have hm := moment_col W hQ ht hW l'
    have := rho0_le_rhoR ht R l'
    calc F1*∑ u,(abs (W u l'))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ))) ≤ F1*(Qc*rho0 t l') :=
          mul_le_mul_of_nonneg_left hm hF0
      _ ≤ F1*(Qc*rhoR t R l') := by gcongr
      _=F1*Qc*rhoR t R l' := by ring
  -- pointwise bound
  have pt : ∀ l l',|x l*((W*midK n c f-midK n c f*W) l l'-
        c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*(W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l')*z l'| ≤
      L/(2*n)*(A l l'*(abs (x l))*(abs (z l'))+B l l'*(abs (x l))*(abs (z l'))) := by
    intro l l'
    have h := mid_freeze W hL hc f l l'
    have e : ∑ u,((abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))+
        (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l')))=A l l'+B l l' := by
      simp only [A,B,sum_add_distrib]
    rw [e] at h
    rw [abs_mul,abs_mul]
    have hx := abs_nonneg (x l); have hz := abs_nonneg (z l')
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx) hz
    nlinarith [this]
  calc _ ≤ ∑ l,∑ l',|x l*((W*midK n c f-midK n c f*W) l l'-
        c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*(W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l')*z l'| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ l,∑ l',L/(2*n)*(A l l'*(abs (x l))*(abs (z l'))+B l l'*(abs (x l))*(abs (z l'))) :=
        sum_le_sum fun l _ => sum_le_sum fun l' _ => pt l l'
    _=L/(2*n)*(∑ l,∑ l',A l l'*(abs (x l))*(abs (z l'))+∑ l,∑ l',B l l'*(abs (x l))*(abs (z l'))) := by
        simp only [← mul_sum,← sum_add_distrib]
    _ ≤ L/(2*n)*(((1/2)*∑ l,F1*Qc*rhoR t R l*x l^2+(1/2)*∑ l,F1*(Qc*rhoR t R l)*z l^2)+
          ((1/2)*∑ l,F1*(Qc*rhoR t R l)*x l^2+(1/2)*∑ l,F1*Qc*rhoR t R l*z l^2)) := by
        gcongr
        · exact wschur_le A hA0 _ _ Arow Acol x z
        · exact wschur_le B hB0 _ _ Brow Bcol x z
    _=L/(2*n)*(F1*Qc)*(∑ l,rhoR t R l*x l^2+∑ l,rhoR t R l*z l^2) := by
        simp only [mul_add,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun l _ => by ring

/-- The depth is `1`-Lipschitz in the torus normal distance. -/
theorem depth_lip_torus (a b : Fin (n+1)) :
    min a.val (n-a.val) ≤ min b.val (n-b.val)+(zN (b-a)).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min,zN_val']
  have hv := fin_sub_val b a
  have hlt := (b-a).isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [min_def]
  split_ifs at hv ⊢ <;> omega

theorem depthR_lip (l u : I) : depthR l ≤ depthR u+torusSteps l u := by
  unfold depthR
  have h := depth_lip_torus l.1 u.1
  have hse := torusSteps_eq l u
  have htr : (0:ℝ) ≤ trd l u := Nat.cast_nonneg _
  have : ((min l.1.val (n-l.1.val):ℕ):ℝ) ≤ ((min u.1.val (n-u.1.val)+(zN (u.1-l.1)).valMinAbs.natAbs:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_add] at this; linarith

/-- Exponential sums restricted to layers of depth at most `D_0`. -/
theorem face_exp_sum (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) (D0 : ℝ) (l : I) :
    ∑ u,(if depthR u ≤ D0 then (abs (W l u)) else 0) ≤
      Q*(2*(1+1/(t/2)))^3*(Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l)) := by
  have pt : ∀ u : I,(if depthR u ≤ D0 then (abs (W l u)) else 0) ≤
      Q*(Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l))*Real.exp (-(t/2)*torusSteps l u) := by
    intro u
    split_ifs with h
    · refine (hW l u).trans ?_
      have hl := depthR_lip l u
      have : Real.exp (-t*torusSteps l u) ≤ (Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l))*Real.exp (-(t/2)*torusSteps l u) := by
        rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      calc Q*Real.exp (-t*torusSteps l u) ≤ Q*((Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l))*Real.exp (-(t/2)*torusSteps l u)) :=
            mul_le_mul_of_nonneg_left this hQ
        _=_ := by ring
    · positivity
  refine (sum_le_sum fun u _ => pt u).trans ?_
  rw [← mul_sum]
  have hs := torus_exp_sum l (show 0<t/2 by positivity)
  have h0 : 0 ≤ Q*(Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l)) := by positivity
  calc Q*(Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l))*∑ u,Real.exp (-(t/2)*torusSteps l u) ≤
        Q*(Real.exp (t/2*D0)*Real.exp (-(t/2)*depthR l))*(2*(1+1/(t/2)))^3 := mul_le_mul_of_nonneg_left hs h0
    _=_ := by ring

theorem row_exp_sum (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) (l : I) :
    ∑ u,(abs (W l u)) ≤ Q*(2*(1+1/(t/2)))^3 := by
  have pt : ∀ u : I,(abs (W l u)) ≤ Q*Real.exp (-(t/2)*torusSteps l u) := by
    intro u
    refine (hW l u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hQ)
    have : (0:ℝ) ≤ torusSteps l u := Nat.cast_nonneg _
    nlinarith
  refine (sum_le_sum fun u _ => pt u).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (torus_exp_sum l (show 0<t/2 by positivity)) hQ

theorem decay_transpose (W : Matrix I I ℝ) {Q t : ℝ} (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) :
    ∀ i j,|Wᵀ i j| ≤ Q*Real.exp (-t*torusSteps i j) := fun i j => by
  rw [transpose_apply,torusSteps_symm]; exact hW j i

/-- The face weight `e^{tR}e^{-td(l)/2}`. -/
def rhoF (t : ℝ) (R : ℕ) (l : I) : ℝ := Real.exp (t*R)*Real.exp (-(t/2)*depthR l)

theorem one_le_rhoF {t : ℝ} (ht : 0<t) {R : ℕ} {l : I} (h : depthR l ≤ R) : 1 ≤ rhoF t R l := by
  unfold rhoF
  rw [← Real.exp_add]; apply Real.one_le_exp
  have : (0:ℝ) ≤ depthR l := by unfold depthR; positivity
  nlinarith

/-- **Rows near a face** of a commutator with a constant midpoint kernel of range `R`. -/
theorem shallow_row (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f)
    {F1 : ℝ} (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1) (x z : I → ℝ) :
    ∑ l,∑ l',(if depthR l ≤ R then
        (abs (x l))*(abs ((W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'))*(abs (z l')) else 0) ≤
      F1*(Q*(2*(1+1/(t/2)))^3)*(∑ l,rhoF t R l*x l^2+∑ l,rhoF t R l*z l^2) := by
  set S := Q*(2*(1+1/(t/2)))^3
  have hS : 0 ≤ S := by positivity
  have hF0 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hF (Classical.arbitrary I))
  have hWt := decay_transpose W hW
  have hrF : ∀ l : I,0 ≤ rhoF t R l := fun l => by unfold rhoF; positivity
  set A1 : I → I → ℝ := fun l l' => ∑ u,(abs (W l u))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))
  set B1 : I → I → ℝ := fun l l' => ∑ u,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (W u l'))
  set A : I → I → ℝ := fun l l' => if depthR l ≤ R then A1 l l'+B1 l l' else 0
  have hA1 : ∀ l l',0 ≤ A1 l l' := fun l l' => sum_nonneg fun u _ => by positivity
  have hB1 : ∀ l l',0 ≤ B1 l l' := fun l l' => sum_nonneg fun u _ => by positivity
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => by
    simp only [A]; split_ifs
    · exact add_nonneg (hA1 l l') (hB1 l l')
    · exact le_refl _
  have hK : ∀ l l',(abs ((W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l')) ≤ A1 l l'+B1 l l' := by
    intro l l'
    simp only [sub_apply,Matrix.mul_apply,midK,one_mul,A1,B1]
    refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
      ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)))
    · exact sum_congr rfl fun u _ => abs_mul _ _
    · exact sum_congr rfl fun u _ => abs_mul _ _
  -- row bound
  have A1row : ∀ l,∑ l',A1 l l' ≤ S*F1 := by
    intro l; simp only [A1]; rw [sum_comm]
    have : ∀ u : I,∑ l' : I,(abs (W l u))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2))) ≤ (abs (W l u))*F1 := by
      intro u; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF u) (abs_nonneg _)
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_exp_sum W hQ ht hW l) hF0
  have B1row : ∀ l,∑ l',B1 l l' ≤ F1*S := by
    intro l; simp only [B1]; rw [sum_comm]
    have : ∀ u : I,∑ l' : I,(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (W u l')) ≤
        (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*S := by
      intro u; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (row_exp_sum W hQ ht hW u) (abs_nonneg _)
    refine (sum_le_sum fun u _ => this u).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hF l) hS
  have Arow : ∀ l,∑ l',A l l' ≤ 2*(F1*S)*rhoF t R l := by
    intro l
    simp only [A]
    split_ifs with h
    · rw [sum_add_distrib]
      have := one_le_rhoF ht h
      have h1 := A1row l; have h2 := B1row l
      have : 0 ≤ F1*S := mul_nonneg hF0 hS
      nlinarith
    · simp only [sum_const_zero]; have := hrF l; positivity
  -- column bound
  have A1col : ∀ l',∑ l,(if depthR l ≤ R then A1 l l' else 0) ≤ F1*(S*rhoF t R l') := by
    intro l'
    have e : ∑ l,(if depthR l ≤ R then A1 l l' else 0)=
        ∑ u,(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))*∑ l,(if depthR l ≤ R then (abs (Wᵀ u l)) else 0) := by
      simp only [A1,transpose_apply,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      split_ifs
      · exact sum_congr rfl fun u _ => by ring
      · simp
    rw [e]
    have pt : ∀ u : I,(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))*∑ l,(if depthR l ≤ R then (abs (Wᵀ u l)) else 0) ≤
        (abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))*(S*(Real.exp (t/2*R)*Real.exp (-(t/2)*depthR u))) :=
      fun u => mul_le_mul_of_nonneg_left (face_exp_sum Wᵀ hQ ht hWt R u) (abs_nonneg _)
    refine (sum_le_sum fun u _ => pt u).trans ?_
    refine prof_gen (R:=R) l' _ _ (fun u => abs_nonneg _) (fun u hu => by rw [hf _ _ hu,abs_zero]) (hF' l')
      (mul_nonneg hS (hrF l')) (fun u hu => ?_)
    refine mul_le_mul_of_nonneg_left ?_ hS
    have hd := depth_shift l' u hu
    unfold rhoF
    rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have B1col : ∀ l',∑ l,(if depthR l ≤ R then B1 l l' else 0) ≤ F1*(S*rhoF t R l') := by
    intro l'
    have inner : ∀ u : I,∑ l : I,(if depthR l ≤ (R:ℝ) then (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) else (0:ℝ)) ≤
        if depthR u ≤ 2*(R:ℝ) then F1 else 0 := by
      intro u
      split_ifs with hu
      · refine (sum_le_sum fun l _ => ?_).trans (hF' u)
        split_ifs
        · exact le_refl _
        · exact abs_nonneg _
      · refine le_of_eq (sum_eq_zero fun l _ => ?_)
        split_ifs with hl
        · by_cases hr : (|((l.1:ℕ):ℤ)-((u.1:ℕ):ℤ)|) ≤ R
          · exfalso
            have := depth_shift (R:=R) u l hr
            push_neg at hu; linarith
          · rw [hf _ _ (not_le.mp hr),abs_zero]
        · rfl
    have e : ∑ l,(if depthR l ≤ R then B1 l l' else 0)=
        ∑ u : I,(abs (W u l'))*∑ l : I,(if depthR l ≤ (R:ℝ) then (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) else (0:ℝ)) := by
      simp only [B1,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      split_ifs
      · exact sum_congr rfl fun u _ => by ring
      · simp
    rw [e]
    have pt : ∀ u : I,(abs (W u l'))*∑ l : I,(if depthR l ≤ (R:ℝ) then (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) else (0:ℝ)) ≤
        F1*(if depthR u ≤ 2*(R:ℝ) then (abs (Wᵀ l' u)) else 0) := by
      intro u
      refine (mul_le_mul_of_nonneg_left (inner u) (abs_nonneg _)).trans (le_of_eq ?_)
      rw [transpose_apply]; split_ifs <;> ring
    refine (sum_le_sum fun u _ => pt u).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hF0
    refine (face_exp_sum Wᵀ hQ ht hWt (2*(R:ℝ)) l').trans (le_of_eq ?_)
    unfold rhoF; rw [show t/2*(2*(R:ℝ))=t*R by ring]
  have Acol : ∀ l',∑ l,A l l' ≤ 2*(F1*S)*rhoF t R l' := by
    intro l'
    have e : ∑ l,A l l'=∑ l,(if depthR l ≤ R then A1 l l' else 0)+∑ l,(if depthR l ≤ R then B1 l l' else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_
      simp only [A]; split_ifs <;> ring
    rw [e]
    have := A1col l'; have := B1col l'
    nlinarith
  have pt : ∀ l l',(if depthR l ≤ R then
      (abs (x l))*(abs ((W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'))*(abs (z l')) else 0) ≤
      A l l'*(abs (x l))*(abs (z l')) := by
    intro l l'
    simp only [A]
    split_ifs
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK l l') (abs_nonneg (x l))) (abs_nonneg (z l'))
      nlinarith [this]
    · simp
  refine (sum_le_sum fun l _ => sum_le_sum fun l' _ => pt l l').trans ?_
  refine (wschur_le A hA0 _ _ Arow Acol x z).trans (le_of_eq ?_)
  simp only [mul_add,mul_sum]
  congr 1 <;> refine sum_congr rfl fun l _ => by ring

/-- The reflected profile. -/
def reflP (f : ℤ → Face M → ℝ) : ℤ → Face M → ℝ := fun d y => f (-d) (-y)

theorem midK_transpose_gen (c : ℝ → ℝ) (f : ℤ → Face M → ℝ) : (midK n c f)ᵀ=midK n c (reflP f) := by
  ext l l'
  simp only [transpose_apply,midK,reflP]
  rw [add_comm (((l'.1:ℕ):ℝ))]
  congr 2 <;> [push_cast; abel] <;> ring

theorem reflP_range {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) : NRange R (reflP f) := by
  intro d y h; simp only [reflP]; exact hf _ _ (by rwa [abs_neg])

/-- **Columns near a face**, by transposition. -/
theorem shallow_col (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f)
    {F1 : ℝ} (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1) (x z : I → ℝ) :
    ∑ l,∑ l',(if depthR l' ≤ R then
        (abs (x l))*(abs ((W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'))*(abs (z l')) else 0) ≤
      F1*(Q*(2*(1+1/(t/2)))^3)*(∑ l,rhoF t R l*z l^2+∑ l,rhoF t R l*x l^2) := by
  have hG : ∀ v : I,∑ u : I,(abs (reflP f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1 := by
    intro v; simp only [reflP,neg_sub]; exact hF' v
  have hG' : ∀ v : I,∑ u : I,(abs (reflP f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1 := by
    intro v; simp only [reflP,neg_sub]; exact hF v
  have h := shallow_row Wᵀ hQ ht (decay_transpose W hW) (reflP_range hf) hG hG' z x
  refine le_of_eq_of_le ?_ h
  rw [sum_comm]
  refine sum_congr rfl fun l' _ => sum_congr rfl fun l _ => ?_
  split_ifs
  · have e : (W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'=
        -(Wᵀ*midK n (fun _ => 1) (reflP f)-midK n (fun _ => 1) (reflP f)*Wᵀ) l' l := by
      rw [← midK_transpose_gen]
      simp only [← transpose_mul,sub_apply,transpose_apply]; ring
    rw [e,abs_neg]; ring
  · rfl

/-- **The commutator of a periodic exponentially local kernel with a midpoint kernel**
(directional.tex, le:dir-transport, precision (P2)): in quadratic form it is `O(1/n)` with the
weight `ρ_R`, plus face terms with the exponential face weight `ρ_F`. -/
theorem per_mid_comm_form (w : I → ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|perK w i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L c0 : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) (hc0 : ∀ x,|c x| ≤ c0) {R : ℕ} (hR : 2*R<n+1)
    {f : ℤ → Face M → ℝ} (hf : NRange R f) {F1 : ℝ}
    (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1) (x z : I → ℝ) :
    |∑ l,∑ l',x l*(perK w*midK n c f-midK n c f*perK w) l l'*z l'| ≤
      L/(2*n)*(F1*(Q*(2*(1+1/(t/2)))^3))*(∑ l,rhoR t R l*x l^2+∑ l,rhoR t R l*z l^2)+
      c0*(F1*(Q*(2*(1+1/(t/2)))^3))*(2*(∑ l,rhoF t R l*x l^2+∑ l,rhoF t R l*z l^2)) := by
  set W := perK w
  set K1 := W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W
  set μ : I → I → ℝ := fun l l' => (((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)
  have hc0' : 0 ≤ c0 := (abs_nonneg _).trans (hc0 0)
  have split : ∑ l,∑ l',x l*(W*midK n c f-midK n c f*W) l l'*z l'=
      ∑ l,∑ l',x l*((W*midK n c f-midK n c f*W) l l'-c (μ l l')*K1 l l')*z l'+
      ∑ l,∑ l',x l*(c (μ l l')*K1 l l')*z l' := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun l' _ => by ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add (freeze_form W hQ ht hW hL hc hf hF hF' x z) ?_)
  have pt : ∀ l l',|x l*(c (μ l l')*K1 l l')*z l'| ≤
      c0*((if depthR l ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0)+
        (if depthR l' ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0)) := by
    intro l l'
    have e : |x l*(c (μ l l')*K1 l l')*z l'|=(abs (c (μ l l')))*((abs (x l))*(abs (K1 l l'))*(abs (z l'))) := by
      simp only [abs_mul]; ring
    rw [e]
    have h0 : 0 ≤ (abs (x l))*(abs (K1 l l'))*(abs (z l')) := by positivity
    by_cases hl : depthR l ≤ R
    · rw [if_pos hl]
      have : 0 ≤ (if depthR l' ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0) := by
        split_ifs <;> [exact h0; exact le_refl _]
      nlinarith [mul_le_mul_of_nonneg_right (hc0 (μ l l')) h0]
    · by_cases hl' : depthR l' ≤ R
      · rw [if_neg hl,if_pos hl']
        nlinarith [mul_le_mul_of_nonneg_right (hc0 (μ l l')) h0]
      · have deep : ∀ v : I,¬depthR v ≤ R → R ≤ v.1.val ∧ v.1.val+R ≤ n := by
          intro v hv
          unfold depthR at hv
          have hv2 : (R:ℝ) < ((min v.1.val (n-v.1.val):ℕ):ℝ) := lt_of_not_ge hv
          have hv' : R < min v.1.val (n-v.1.val) := by exact_mod_cast hv2
          have := v.1.isLt
          constructor <;> [exact (lt_min_iff.mp hv').1.le; omega]
        have hK : K1 l l'=0 := per_mid_comm_deep hf hR w l l' (deep l hl) (deep l' hl')
        rw [hK,abs_zero,mul_zero,zero_mul,mul_zero]
        rw [if_neg hl,if_neg hl']; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum fun l _ => sum_le_sum fun l' _ => pt l l').trans ?_
  have h1 := shallow_row W hQ ht hW hf hF hF' x z
  have h2 := shallow_col W hQ ht hW hf hF hF' x z
  have e : ∑ l,∑ l',c0*((if depthR l ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0)+
        (if depthR l' ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0))=
      c0*(∑ l,∑ l',(if depthR l ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0)+
        ∑ l,∑ l',(if depthR l' ≤ R then (abs (x l))*(abs (K1 l l'))*(abs (z l')) else 0)) := by
    rw [← sum_add_distrib,mul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib,mul_sum]
  rw [e]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0'
  refine this.trans (le_of_eq ?_)
  ring

/-- The hypotheses on one midpoint kernel entry: `L`-Lipschitz coefficient bounded by `c_0`, profile
of normal range `R` with row and column sums at most `F_1`. -/
def GoodMid (L c0 : ℝ) (R : ℕ) (F1 : ℝ) (c : ℝ → ℝ) (f : ℤ → Face M → ℝ) : Prop :=
  (∀ x y,|c x-c y| ≤ L*|x-y|) ∧ (∀ x,|c x| ≤ c0) ∧ NRange R f ∧
    (∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1) ∧
    (∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1)

/-- The bound of `per_mid_comm_form`. -/
def commBd (t L c0 F1 Q : ℝ) (R : ℕ) (x z : I → ℝ) : ℝ :=
  L/(2*n)*(F1*(Q*(2*(1+1/(t/2)))^3))*(∑ l,rhoR t R l*x l^2+∑ l,rhoR t R l*z l^2)+
    c0*(F1*(Q*(2*(1+1/(t/2)))^3))*(2*(∑ l,rhoF t R l*x l^2+∑ l,rhoF t R l*z l^2))

theorem commBd_add (t L c0 F1 Q : ℝ) (R : ℕ) (x1 x2 z1 z2 : I → ℝ) :
    commBd t L c0 F1 Q R x1 z1+commBd t L c0 F1 Q R x1 z2+commBd t L c0 F1 Q R x2 z1+commBd t L c0 F1 Q R x2 z2=
      2*(L/(2*n)*(F1*(Q*(2*(1+1/(t/2)))^3))*((∑ l,rhoR t R l*x1 l^2+∑ l,rhoR t R l*x2 l^2)+
          (∑ l,rhoR t R l*z1 l^2+∑ l,rhoR t R l*z2 l^2))+
        c0*(F1*(Q*(2*(1+1/(t/2)))^3))*(2*((∑ l,rhoF t R l*x1 l^2+∑ l,rhoF t R l*x2 l^2)+
          (∑ l,rhoF t R l*z1 l^2+∑ l,rhoF t R l*z2 l^2)))) := by
  unfold commBd; ring

/-- **Block version**: the commutator of `diag(W,W)` with a `2×2` block matrix of midpoint
kernels, in quadratic form on the energy coordinates `y=(m,p)`. This is the remainder
`X=W^{-1}(FW-WF)` of `per_offdiag` before the factor `W^{-1}`. -/
theorem blk_comm_form (w : I → ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|perK w i j| ≤ Q*Real.exp (-t*torusSteps i j)) {L c0 F1 : ℝ} (hL : 0 ≤ L) {R : ℕ}
    (hR : 2*R<n+1) {c11 c12 c21 c22 : ℝ → ℝ} {f11 f12 f21 f22 : ℤ → Face M → ℝ}
    (g11 : GoodMid (n:=n) L c0 R F1 c11 f11) (g12 : GoodMid (n:=n) L c0 R F1 c12 f12)
    (g21 : GoodMid (n:=n) L c0 R F1 c21 f21) (g22 : GoodMid (n:=n) L c0 R F1 c22 f22) (x z : I ⊕ I → ℝ) :
    |∑ a,∑ b,x a*(fromBlocks (perK w) 0 0 (perK w)*fromBlocks (midK n c11 f11) (midK n c12 f12)
        (midK n c21 f21) (midK n c22 f22)-fromBlocks (midK n c11 f11) (midK n c12 f12)
        (midK n c21 f21) (midK n c22 f22)*fromBlocks (perK w) 0 0 (perK w)) a b*z b| ≤
      commBd t L c0 F1 Q R (x ∘ Sum.inl) (z ∘ Sum.inl)+commBd t L c0 F1 Q R (x ∘ Sum.inl) (z ∘ Sum.inr)+
        commBd t L c0 F1 Q R (x ∘ Sum.inr) (z ∘ Sum.inl)+commBd t L c0 F1 Q R (x ∘ Sum.inr) (z ∘ Sum.inr) := by
  have B : ∀ {c : ℝ → ℝ} {f : ℤ → Face M → ℝ},GoodMid (n:=n) L c0 R F1 c f → ∀ x z : I → ℝ,
      |∑ l,∑ l',x l*(perK w*midK n c f-midK n c f*perK w) l l'*z l'| ≤ commBd t L c0 F1 Q R x z :=
    fun {c f} g x z => per_mid_comm_form w hQ ht hW hL g.1 g.2.1 hR g.2.2.1 g.2.2.2.1 g.2.2.2.2 x z
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [sub_apply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Fintype.sum_sum_type,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
  set S11 := ∑ l,∑ l',x (Sum.inl l)*(perK w*midK n c11 f11-midK n c11 f11*perK w) l l'*z (Sum.inl l')
  set S12 := ∑ l,∑ l',x (Sum.inl l)*(perK w*midK n c12 f12-midK n c12 f12*perK w) l l'*z (Sum.inr l')
  set S21 := ∑ l,∑ l',x (Sum.inr l)*(perK w*midK n c21 f21-midK n c21 f21*perK w) l l'*z (Sum.inl l')
  set S22 := ∑ l,∑ l',x (Sum.inr l)*(perK w*midK n c22 f22-midK n c22 f22*perK w) l l'*z (Sum.inr l')
  have hsum : ∀ X : ℝ,X=S11+S12+(S21+S22) → |X| ≤ |S11|+|S12|+(|S21|+|S22|) := by
    intro X hX; rw [hX]; exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _)) (abs_add_le _ _))
  refine (hsum _ ?_).trans ?_
  · simp only [S11,S12,S21,S22,sub_apply,sum_add_distrib]
  have h11 := B g11 (x ∘ Sum.inl) (z ∘ Sum.inl)
  have h12 := B g12 (x ∘ Sum.inl) (z ∘ Sum.inr)
  have h21 := B g21 (x ∘ Sum.inr) (z ∘ Sum.inl)
  have h22 := B g22 (x ∘ Sum.inr) (z ∘ Sum.inr)
  simp only [Function.comp] at h11 h12 h21 h22
  linarith

/-- A face weight `α+βe^{-(t/2)d}` moves through an exponentially local kernel of rate `s ≥ t`. -/
theorem weight_move (U : Matrix I I ℝ) {Q s t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t) (hts : t ≤ s)
    (hU : ∀ i j,|U i j| ≤ Q*Real.exp (-s*torusSteps i j)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (u : I) :
    ∑ l,(α+β*Real.exp (-(t/2)*depthR l))*(abs (U l u)) ≤
      Q*(2*(1+1/(s-t/2)))^3*(α+β*Real.exp (-(t/2)*depthR u)) := by
  have hs2 : 0<s-t/2 := by linarith
  have pt : ∀ l : I,(α+β*Real.exp (-(t/2)*depthR l))*(abs (U l u)) ≤
      Q*(α+β*Real.exp (-(t/2)*depthR u))*Real.exp (-(s-t/2)*torusSteps u l) := by
    intro l
    have hst : (torusSteps l u:ℝ)=torusSteps u l := by rw [torusSteps_symm]
    have h0 : (0:ℝ) ≤ torusSteps u l := Nat.cast_nonneg _
    have hU' : (abs (U l u)) ≤ Q*Real.exp (-s*torusSteps u l) := by rw [← hst]; exact hU l u
    have hd := depthR_lip u l
    have e1 : Real.exp (-s*torusSteps u l) ≤ Real.exp (-(s-t/2)*torusSteps u l) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (-(t/2)*depthR l)*Real.exp (-s*torusSteps u l) ≤
        Real.exp (-(t/2)*depthR u)*Real.exp (-(s-t/2)*torusSteps u l) := by
      rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have ha : 0 ≤ α+β*Real.exp (-(t/2)*depthR l) := by positivity
    calc (α+β*Real.exp (-(t/2)*depthR l))*(abs (U l u)) ≤ (α+β*Real.exp (-(t/2)*depthR l))*(Q*Real.exp (-s*torusSteps u l)) :=
          mul_le_mul_of_nonneg_left hU' ha
      _=Q*(α*Real.exp (-s*torusSteps u l)+β*(Real.exp (-(t/2)*depthR l)*Real.exp (-s*torusSteps u l))) := by ring
      _ ≤ Q*(α*Real.exp (-(s-t/2)*torusSteps u l)+β*(Real.exp (-(t/2)*depthR u)*Real.exp (-(s-t/2)*torusSteps u l))) := by
          gcongr
      _=_ := by ring
  refine (sum_le_sum fun l _ => pt l).trans ?_
  rw [← mul_sum]
  have h0 : 0 ≤ Q*(α+β*Real.exp (-(t/2)*depthR u)) := by positivity
  calc Q*(α+β*Real.exp (-(t/2)*depthR u))*∑ l,Real.exp (-(s-t/2)*torusSteps u l) ≤
        Q*(α+β*Real.exp (-(t/2)*depthR u))*(2*(1+1/(s-t/2)))^3 := mul_le_mul_of_nonneg_left (torus_exp_sum u hs2) h0
    _=_ := by ring

/-- **Weighted norms through a kernel** (Cauchy–Schwarz): if the row sums are at most `A` and the
weight moves through the columns with factor `K`, then
`∑ρ(Uy)^2 ≤ A·K·∑ρy^2`. -/
theorem weight_conj (U : Matrix I I ℝ) (ρ : I → ℝ) (hρ : ∀ l,0 ≤ ρ l) {A K : ℝ}
    (hA : ∀ l,∑ u,(abs (U l u)) ≤ A) (hK : ∀ u,∑ l,ρ l*(abs (U l u)) ≤ K*ρ u) (y : I → ℝ) :
    ∑ l,ρ l*(∑ u,U l u*y u)^2 ≤ A*K*∑ u,ρ u*y u^2 := by
  have hA0 : 0 ≤ A := (sum_nonneg fun u _ => abs_nonneg _).trans (hA (Classical.arbitrary I))
  have cs : ∀ l,(∑ u,U l u*y u)^2 ≤ A*∑ u,(abs (U l u))*y u^2 := by
    intro l
    have h1 : |∑ u,U l u*y u| ≤ ∑ u,(abs (U l u))*(abs (y u)) :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    have h2 : (∑ u,(abs (U l u))*(abs (y u)))^2 ≤ (∑ u,(abs (U l u)))*∑ u,(abs (U l u))*y u^2 := by
      have key := Finset.sum_mul_sq_le_sq_mul_sq univ (fun u => Real.sqrt (abs (U l u)))
        (fun u => Real.sqrt (abs (U l u))*(abs (y u)))
      have ea : ∀ u,Real.sqrt (abs (U l u))*(Real.sqrt (abs (U l u))*(abs (y u)))=(abs (U l u))*(abs (y u)) := by
        intro u; rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
      have eb : ∀ u,Real.sqrt (abs (U l u))^2=(abs (U l u)) := fun u => Real.sq_sqrt (abs_nonneg _)
      have ec : ∀ u,(Real.sqrt (abs (U l u))*(abs (y u)))^2=(abs (U l u))*y u^2 := by
        intro u; rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
      simp only [ea,eb,ec] at key
      exact key
    have h3 : (∑ u,U l u*y u)^2 ≤ (∑ u,(abs (U l u))*(abs (y u)))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : 0 ≤ ∑ u,(abs (U l u))*y u^2 := sum_nonneg fun u _ => by positivity
    nlinarith [mul_le_mul_of_nonneg_right (hA l) h4]
  calc ∑ l,ρ l*(∑ u,U l u*y u)^2 ≤ ∑ l,ρ l*(A*∑ u,(abs (U l u))*y u^2) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (cs l) (hρ l)
    _=A*∑ u,(∑ l,ρ l*(abs (U l u)))*y u^2 := by
        simp only [mul_sum,sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun l _ => by ring
    _ ≤ A*∑ u,K*ρ u*y u^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) hA0
        exact mul_le_mul_of_nonneg_right (hK u) (sq_nonneg _)
    _=A*K*∑ u,ρ u*y u^2 := by rw [mul_sum,mul_sum]; exact sum_congr rfl fun u _ => by ring

/-- The weighted square sum on both components of `y=(m,p)`. -/
def wsum (ρ : I → ℝ) (y : I ⊕ I → ℝ) : ℝ := ∑ l,ρ l*y (Sum.inl l)^2+∑ l,ρ l*y (Sum.inr l)^2

/-- A left factor moves onto the left vector. -/
theorem pair_left {X : Type*} [Fintype X] (P C : Matrix X X ℝ) (y z : X → ℝ) :
    ∑ a,∑ b,y a*(P*C) a b*z b=∑ a,∑ b,(∑ c,P c a*y c)*C a b*z b := by
  simp only [Matrix.mul_apply,sum_mul,mul_sum]
  calc ∑ a,∑ b,∑ c,y a*(P a c*C c b)*z b=∑ b,∑ a,∑ c,y a*(P a c*C c b)*z b := sum_comm
    _=∑ b,∑ c,∑ a,y a*(P a c*C c b)*z b := sum_congr rfl fun b _ => sum_comm
    _=∑ c,∑ b,∑ a,y a*(P a c*C c b)*z b := sum_comm
    _=_ := sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- **The off-diagonal remainder** `X=W^{-1}(FW-WF)` of `per_offdiag`, in quadratic form
(directional.tex, le:dir-transport, (P2)): for midpoint-kernel blocks `F`, with the decay of
`Ω^{-1}` (rate `t`) and of `U` (rate `s ≥ t`), it is `O(1/n)` with the weight `ρ_R` plus the
exponential face weight `ρ_F`. -/
theorem offX_form {ν : ℝ} (hν : 0<ν) {Qi Qu t s : ℝ} (hQi : 0 ≤ Qi) (hQu : 0 ≤ Qu) (ht : 0<t) (hts : t ≤ s)
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    (hu : ∀ i j : I,|bareRoot ν n M i j| ≤ Qu*Real.exp (-s*torusSteps i j))
    {L c0 F1 : ℝ} (hL : 0 ≤ L) (hc0 : 0 ≤ c0) {R : ℕ} (hR : 2*R<n+1)
    {c11 c12 c21 c22 : ℝ → ℝ} {f11 f12 f21 f22 : ℤ → Face M → ℝ}
    (g11 : GoodMid (n:=n) L c0 R F1 c11 f11) (g12 : GoodMid (n:=n) L c0 R F1 c12 f12)
    (g21 : GoodMid (n:=n) L c0 R F1 c21 f21) (g22 : GoodMid (n:=n) L c0 R F1 c22 f22) (y z : I ⊕ I → ℝ) :
    |∑ a,∑ b,y a*(Wim (n:=n) (M:=M) ν*(fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21) (midK n c22 f22)*Wm (n:=n) (M:=M) ν-
        Wm (n:=n) (M:=M) ν*fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21) (midK n c22 f22))) a b*z b| ≤
      2*(L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*wsum (rhoR t R) y+wsum (rhoR t R) z)+
        c0*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          (2*((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*wsum (rhoF t R) y+wsum (rhoF t R) z))) := by
  set U := bareRoot ν n M
  set w : I → ℝ := fun d => (bareRoot ν n M)⁻¹ d 0
  set F := fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21) (midK n c22 f22)
  have hWm : Wm (n:=n) (M:=M) ν=fromBlocks (perK w) 0 0 (perK w) := by
    rw [Wm,← invRoot_perK hν]
  have hw : ∀ i j,|perK w i j| ≤ Qi*Real.exp (-t*torusSteps i j) := by
    intro i j; rw [← invRoot_perK hν]; exact hi i j
  set x : I ⊕ I → ℝ := fun a => ∑ c,Wim (n:=n) (M:=M) ν c a*y c
  rw [pair_left]
  have eneg : ∑ a,∑ b,x a*(F*Wm (n:=n) (M:=M) ν-Wm (n:=n) (M:=M) ν*F) a b*z b=
      -∑ a,∑ b,x a*(fromBlocks (perK w) 0 0 (perK w)*F-F*fromBlocks (perK w) 0 0 (perK w)) a b*z b := by
    rw [hWm,← sum_neg_distrib]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun b _ => ?_
    simp only [sub_apply]; ring
  change |∑ a,∑ b,x a*(F*Wm (n:=n) (M:=M) ν-Wm (n:=n) (M:=M) ν*F) a b*z b| ≤ _
  rw [eneg,abs_neg]
  refine (blk_comm_form w hQi ht hw hL hR g11 g12 g21 g22 x z).trans ?_
  rw [commBd_add]
  -- the blocks of `x` are `U` applied to the blocks of `y`
  have hUt := bare_root_symm (n:=n) (M:=M) hν
  have xl : ∀ l : I,(x ∘ Sum.inl) l=∑ u,U l u*y (Sum.inl u) := by
    intro l; simp only [Function.comp,x,Wim,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₁,
      Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
    refine sum_congr rfl fun u _ => ?_
    rw [← hUt]; rfl
  have xr : ∀ l : I,(x ∘ Sum.inr) l=∑ u,U l u*y (Sum.inr u) := by
    intro l; simp only [Function.comp,x,Wim,Fintype.sum_sum_type,fromBlocks_apply₁₂,fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_mul,sum_const_zero,zero_add]
    refine sum_congr rfl fun u _ => ?_
    rw [← hUt]; rfl
  have hs : 0<s := lt_of_lt_of_le ht hts
  have hA : ∀ l,∑ u,(abs (U l u)) ≤ Qu*(2*(1+1/(s/2)))^3 := row_exp_sum U hQu hs hu
  set AK := Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3)
  have convR : ∀ v : I → ℝ,∑ l,rhoR t R l*(∑ u,U l u*v u)^2 ≤ AK*∑ l,rhoR t R l*v l^2 := by
    intro v
    refine weight_conj U _ (fun l => (rho0_nonneg ht l).trans (rho0_le_rhoR ht R l)) hA (fun u => ?_) v
    have := weight_move U hQu ht hts hu (α:=2/t) (β:=(n+1)*Real.exp (t/2*R)) (by positivity) (by positivity) u
    unfold rhoR; simpa only [mul_assoc] using this
  have convF : ∀ v : I → ℝ,∑ l,rhoF t R l*(∑ u,U l u*v u)^2 ≤ AK*∑ l,rhoF t R l*v l^2 := by
    intro v
    refine weight_conj U _ (fun l => by unfold rhoF; positivity) hA (fun u => ?_) v
    have := weight_move U hQu ht hts hu (α:=0) (β:=Real.exp (t*R)) (le_refl _) (by positivity) u
    unfold rhoF; simpa only [zero_add] using this
  have e1 : ∑ l,rhoR t R l*(x ∘ Sum.inl) l^2+∑ l,rhoR t R l*(x ∘ Sum.inr) l^2 ≤ AK*wsum (rhoR t R) y := by
    simp only [xl,xr,wsum,mul_add]
    exact add_le_add (convR _) (convR _)
  have e2 : ∑ l,rhoF t R l*(x ∘ Sum.inl) l^2+∑ l,rhoF t R l*(x ∘ Sum.inr) l^2 ≤ AK*wsum (rhoF t R) y := by
    simp only [xl,xr,wsum,mul_add]
    exact add_le_add (convF _) (convF _)
  have ez1 : ∑ l,rhoR t R l*(z ∘ Sum.inl) l^2+∑ l,rhoR t R l*(z ∘ Sum.inr) l^2=wsum (rhoR t R) z := rfl
  have ez2 : ∑ l,rhoF t R l*(z ∘ Sum.inl) l^2+∑ l,rhoF t R l*(z ∘ Sum.inr) l^2=wsum (rhoF t R) z := rfl
  rw [ez1,ez2]
  have k1 : 0 ≤ L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3)) := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (g11.2.2.2.1 (Classical.arbitrary I))
    positivity
  have k2 : 0 ≤ c0*(F1*(Qi*(2*(1+1/(t/2)))^3)) := by
    have : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (g11.2.2.2.1 (Classical.arbitrary I))
    positivity
  have := mul_le_mul_of_nonneg_left e1 k1
  have := mul_le_mul_of_nonneg_left e2 k2
  nlinarith

/-- `D=diag(U,1)`: the realization in the energy coordinates `y=(m,p)` is `D(·)D` (`realMat`). -/
def Dm (ν : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ := fromBlocks (bareRoot ν n M) 0 0 1

theorem root_inv_comm {ν : ℝ} (hν : 0<ν) : bareRoot ν n M*(bareRoot ν n M)⁻¹=(bareRoot ν n M)⁻¹*bareRoot ν n M := by
  rw [Matrix.mul_nonsing_inv _ (root_unit hν),Matrix.nonsing_inv_mul _ (root_unit hν)]

theorem Dm_Wm {ν : ℝ} (hν : 0<ν) : Dm (n:=n) (M:=M) ν*Wm ν=Wm ν*Dm ν := by
  rw [Dm,Wm,fromBlocks_multiply,fromBlocks_multiply]; simp [root_inv_comm hν]

theorem Dm_Wim (ν : ℝ) : Dm (n:=n) (M:=M) ν*Wim ν=Wim ν*Dm ν := by
  rw [Dm,Wim,fromBlocks_multiply,fromBlocks_multiply]; simp

theorem conjX {ν : ℝ} (hν : 0<ν) (F0 : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    Wim (n:=n) (M:=M) ν*((Dm ν*F0*Dm ν)*Wm ν-Wm ν*(Dm ν*F0*Dm ν))=
      Dm ν*(Wim ν*(F0*Wm ν-Wm ν*F0))*Dm ν := by
  have h1 := Dm_Wm (n:=n) (M:=M) hν
  have h2 := Dm_Wim (n:=n) (M:=M) ν
  have h3 := Wim_Wm (n:=n) (M:=M) hν
  simp only [mul_sub,sub_mul,mul_assoc]
  congr 1
  · rw [h1,← mul_assoc (Wim ν),← h2,mul_assoc]
  · rw [← mul_assoc (Wim ν),h3,Matrix.one_mul,← mul_assoc (Wim ν) (Wm ν),h3,Matrix.one_mul]

theorem pair_right {X : Type*} [Fintype X] (C P : Matrix X X ℝ) (y z : X → ℝ) :
    ∑ a,∑ b,y a*(C*P) a b*z b=∑ a,∑ b,y a*C a b*(∑ c,P b c*z c) := by
  simp only [Matrix.mul_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ b,∑ c,y a*(C a c*P c b)*z b=∑ c,∑ b,y a*(C a c*P c b)*z b := sum_comm
    _=_ := sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring

/-- **The off-diagonal remainder for a realization-shaped `F=DF_0D`** (`D=diag(U,1)`, `F_0` of
midpoint-kernel blocks): `D` commutes with `W` and `W^{-1}` (`conjX`), so `offX_form` applies to
`Dy`, `Dz`, and the weights move through `U`. -/
theorem offX_conj_form {ν : ℝ} (hν : 0<ν) {Qi Qu t s : ℝ} (hQi : 0 ≤ Qi) (hQu : 0 ≤ Qu) (ht : 0<t) (hts : t ≤ s)
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    (hu : ∀ i j : I,|bareRoot ν n M i j| ≤ Qu*Real.exp (-s*torusSteps i j))
    {L c0 F1 : ℝ} (hL : 0 ≤ L) (hc0 : 0 ≤ c0) {R : ℕ} (hR : 2*R<n+1)
    {c11 c12 c21 c22 : ℝ → ℝ} {f11 f12 f21 f22 : ℤ → Face M → ℝ}
    (g11 : GoodMid (n:=n) L c0 R F1 c11 f11) (g12 : GoodMid (n:=n) L c0 R F1 c12 f12)
    (g21 : GoodMid (n:=n) L c0 R F1 c21 f21) (g22 : GoodMid (n:=n) L c0 R F1 c22 f22) (y z : I ⊕ I → ℝ) :
    |∑ a,∑ b,y a*(Wim (n:=n) (M:=M) ν*((Dm (n:=n) (M:=M) ν*fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21)
        (midK n c22 f22)*Dm (n:=n) (M:=M) ν)*Wm (n:=n) (M:=M) ν-Wm (n:=n) (M:=M) ν*(Dm (n:=n) (M:=M) ν*fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21)
        (midK n c22 f22)*Dm (n:=n) (M:=M) ν))) a b*z b| ≤
      2*(L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) z)+
        c0*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          (2*((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) z))) := by
  set U := bareRoot ν n M
  set AK := Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3)
  set F0 := fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21) (midK n c22 f22)
  rw [conjX hν F0,pair_right,pair_left]
  set y' : I ⊕ I → ℝ := fun a => ∑ c,Dm (n:=n) (M:=M) ν c a*y c
  set z' : I ⊕ I → ℝ := fun b => ∑ c,Dm (n:=n) (M:=M) ν b c*z c
  have h := offX_form hν hQi hQu ht hts hi hu hL hc0 hR g11 g12 g21 g22 y' z'
  refine h.trans ?_
  have hUt := bare_root_symm (n:=n) (M:=M) hν
  have hs : 0<s := lt_of_lt_of_le ht hts
  have hA : ∀ l,∑ u,(abs (U l u)) ≤ Qu*(2*(1+1/(s/2)))^3 := row_exp_sum U hQu hs hu
  have hs2 : 0<s-t/2 := by linarith
  have hAK : 0 ≤ AK := by
    have : 0 ≤ 1/(s/2) := div_nonneg zero_le_one (by linarith)
    have : 0 ≤ 1/(s-t/2) := div_nonneg zero_le_one hs2.le
    simp only [AK]; positivity
  have yl : ∀ l : I,y' (Sum.inl l)=∑ u,U l u*y (Sum.inl u) := by
    intro l; simp only [y',Dm,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₁,
      Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
    refine sum_congr rfl fun u _ => ?_
    rw [← hUt]; rfl
  have yr : ∀ l : I,y' (Sum.inr l)=y (Sum.inr l) := by
    intro l; simp [y',Dm,Fintype.sum_sum_type,Matrix.one_apply]
  have zl : ∀ l : I,z' (Sum.inl l)=∑ u,U l u*z (Sum.inl u) := by
    intro l; simp only [z',Dm,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
    rfl
  have zr : ∀ l : I,z' (Sum.inr l)=z (Sum.inr l) := by
    intro l; simp [z',Dm,Fintype.sum_sum_type,Matrix.one_apply]
  have convW : ∀ (ρ : I → ℝ),(∀ l,0 ≤ ρ l) → (∀ u,∑ l,ρ l*(abs (U l u)) ≤ (Qu*(2*(1+1/(s-t/2)))^3)*ρ u) →
      ∀ (v w : I ⊕ I → ℝ),(∀ l,w (Sum.inl l)=∑ u,U l u*v (Sum.inl u)) → (∀ l,w (Sum.inr l)=v (Sum.inr l)) →
      wsum ρ w ≤ (AK+1)*wsum ρ v := by
    intro ρ hρ hK v w hl hr
    unfold wsum
    simp only [hl,hr]
    have c1 : ∑ l,ρ l*(∑ u,U l u*v (Sum.inl u))^2 ≤ AK*∑ l,ρ l*v (Sum.inl l)^2 :=
      weight_conj U ρ hρ hA hK (fun u => v (Sum.inl u))
    have p1 : 0 ≤ ∑ l,ρ l*v (Sum.inl l)^2 := sum_nonneg fun l _ => mul_nonneg (hρ l) (sq_nonneg _)
    have p2 : 0 ≤ ∑ l,ρ l*v (Sum.inr l)^2 := sum_nonneg fun l _ => mul_nonneg (hρ l) (sq_nonneg _)
    nlinarith [mul_nonneg hAK p2]
  have hRw : ∀ u,∑ l,rhoR t R l*(abs (U l u)) ≤ (Qu*(2*(1+1/(s-t/2)))^3)*rhoR t R u := by
    intro u
    have := weight_move U hQu ht hts hu (α:=2/t) (β:=(n+1)*Real.exp (t/2*R)) (by positivity) (by positivity) u
    unfold rhoR; simpa only [mul_assoc] using this
  have hFw : ∀ u,∑ l,rhoF t R l*(abs (U l u)) ≤ (Qu*(2*(1+1/(s-t/2)))^3)*rhoF t R u := by
    intro u
    have := weight_move U hQu ht hts hu (α:=0) (β:=Real.exp (t*R)) (le_refl _) (by positivity) u
    unfold rhoF; simpa only [zero_add] using this
  have hR0 : ∀ l : I,0 ≤ rhoR t R l := fun l => (rho0_nonneg ht l).trans (rho0_le_rhoR ht R l)
  have hF0' : ∀ l : I,0 ≤ rhoF t R l := fun l => by unfold rhoF; positivity
  have a1 := convW _ hR0 hRw y y' yl yr
  have a2 := convW _ hR0 hRw z z' zl zr
  have a3 := convW _ hF0' hFw y y' yl yr
  have a4 := convW _ hF0' hFw z z' zl zr
  have hF1 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (g11.2.2.2.1 (Classical.arbitrary I))
  have ht2 : 0 ≤ 1/(t/2) := div_nonneg zero_le_one (by linarith)
  have k1 : 0 ≤ L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3)) := by positivity
  have k2 : 0 ≤ c0*(F1*(Qi*(2*(1+1/(t/2)))^3)) := by positivity
  gcongr
  all_goals first | exact a1 | exact a2 | exact a3 | exact a4

theorem wsum_rotL (ρ : I → ℝ) (y : I ⊕ I → ℝ) :
    wsum ρ (fun a => ∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) c a*y c)=wsum ρ y := by
  simp [wsum,rotS,Fintype.sum_sum_type,Matrix.one_apply,Matrix.neg_apply]
  ring

theorem wsum_rotR (ρ : I → ℝ) (y : I ⊕ I → ℝ) :
    wsum ρ (fun b => ∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) b c*y c)=wsum ρ y := by
  simp [wsum,rotS,Fintype.sum_sum_type,Matrix.one_apply,Matrix.neg_apply]
  ring

/-- **The homological correction removes the off-diagonal part** (directional.tex,
le:dir-transport: "the remaining off-diagonal terms … are removed with precision (P2)"):
for `F=DF_0D` with midpoint-kernel blocks and `H=¼(FS-SF)W`, the derivative of `⟨y,Hy⟩` along
the bare periodic generator plus the polarization off-diagonal part `½(F+SFS)` of `F` is
`-¼(X+SXS)`, at most half the bound of `offX_conj_form` on the diagonal. -/
theorem transport_offdiag {ν : ℝ} (hν : 0<ν) {Qi Qu t s : ℝ} (hQi : 0 ≤ Qi) (hQu : 0 ≤ Qu) (ht : 0<t) (hts : t ≤ s)
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    (hu : ∀ i j : I,|bareRoot ν n M i j| ≤ Qu*Real.exp (-s*torusSteps i j))
    {L c0 F1 : ℝ} (hL : 0 ≤ L) (hc0 : 0 ≤ c0) {R : ℕ} (hR : 2*R<n+1)
    {c11 c12 c21 c22 : ℝ → ℝ} {f11 f12 f21 f22 : ℤ → Face M → ℝ}
    (g11 : GoodMid (n:=n) L c0 R F1 c11 f11) (g12 : GoodMid (n:=n) L c0 R F1 c12 f12)
    (g21 : GoodMid (n:=n) L c0 R F1 c21 f21) (g22 : GoodMid (n:=n) L c0 R F1 c22 f22) (y : I ⊕ I → ℝ) :
    let F := Dm (n:=n) (M:=M) ν*fromBlocks (midK n c11 f11) (midK n c12 f12) (midK n c21 f21) (midK n c22 f22)*Dm ν
    let H : Matrix (I ⊕ I) (I ⊕ I) ℝ := (1/4:ℝ) • ((F*rotS-rotS*F)*Wm ν)
    |∑ a,∑ b,y a*((perGen ν n M)ᵀ*H+H*perGen ν n M+(1/2:ℝ) • (F+rotS*F*rotS) : Matrix (I ⊕ I) (I ⊕ I) ℝ) a b*y b| ≤
      (1/2)*(2*(L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoR t R) y)+
        c0*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          (2*((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) y)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*wsum (rhoF t R) y)))) := by
  intro F H
  set X : Matrix (I ⊕ I) (I ⊕ I) ℝ := Wim (n:=n) (M:=M) ν*(F*Wm ν-Wm ν*F)
  have hper := per_offdiag (n:=n) (M:=M) hν F
  have e : (perGen ν n M)ᵀ*H+H*perGen ν n M+(1/2:ℝ) • (F+rotS*F*rotS)=-((1/4:ℝ) • (X+rotS*X*rotS)) := by
    rw [perGen_tr hν]
    have : -perGen ν n M*H+H*perGen ν n M=-(perGen ν n M*H-H*perGen ν n M) := by noncomm_ring
    rw [this]
    change -(perGen ν n M*((1/4:ℝ) • ((F*rotS-rotS*F)*Wm ν))-((1/4:ℝ) • ((F*rotS-rotS*F)*Wm ν))*perGen ν n M)+_=_
    rw [hper]; abel
  rw [e]
  set Bd := fun (ρa ρb : ℝ) => 2*(L/(2*n)*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*ρa)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*ρa)+
        c0*(F1*(Qi*(2*(1+1/(t/2)))^3))*
          (2*((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))*
              (((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*ρb)+
            ((Qu*(2*(1+1/(s/2)))^3*(Qu*(2*(1+1/(s-t/2)))^3))+1)*ρb))) with hBd
  have h1 := offX_conj_form hν hQi hQu ht hts hi hu hL hc0 hR g11 g12 g21 g22 y y
  have h2 := offX_conj_form hν hQi hQu ht hts hi hu hL hc0 hR g11 g12 g21 g22
    (fun a => ∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) c a*y c) (fun b => ∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) b c*y c)
  rw [wsum_rotL,wsum_rotL,wsum_rotR,wsum_rotR] at h2
  have q2 : ∑ a,∑ b,y a*(rotS*X*rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) a b*y b=
      ∑ a,∑ b,(∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) c a*y c)*X a b*(∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) b c*y c) := by
    rw [pair_right,pair_left]
  have q : ∑ a,∑ b,y a*(-((1/4:ℝ) • (X+rotS*X*rotS)) : Matrix (I ⊕ I) (I ⊕ I) ℝ) a b*y b=
      -(1/4)*(∑ a,∑ b,y a*X a b*y b+∑ a,∑ b,y a*(rotS*X*rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) a b*y b) := by
    simp only [neg_apply,smul_apply,add_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [q,q2,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  have := abs_add_le (∑ a,∑ b,y a*X a b*y b)
    (∑ a,∑ b,(∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) c a*y c)*X a b*(∑ c,(rotS : Matrix (I ⊕ I) (I ⊕ I) ℝ) b c*y c))
  linarith

end
end SlabHeat3D
