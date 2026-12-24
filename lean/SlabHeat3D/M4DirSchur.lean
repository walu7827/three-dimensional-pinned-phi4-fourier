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

end
end SlabHeat3D
