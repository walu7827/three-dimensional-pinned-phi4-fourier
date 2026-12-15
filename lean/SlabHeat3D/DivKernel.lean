import SlabHeat3D.ChebDivided

/-! # M3, Lemma st-spec: the divided difference of the symbol

Paper (proof of Lemma st-spec): "`G_x(z)=(h(z)-h(x))/(z-x)` … `G_x(P)^{-1}-I`
and its first `θ`-derivative are `O(ε)` and exponentially banded (uniform
analyticity, the propagation radius of Chebyshev polynomials and
exponential tails)."

For an even kernel `c` with `|c_m|≤Ke^{-s|m|}`, `divKernel c θ` is the
kernel whose symbol is the divided difference
`(F(α)-F(θ))/(-2cosα+2cosθ)`, `F=symbolOf c` (`symbol_divKernel`). It is
even, `|d_θ(r)|≤(2K/s)Z e^{-s|r|/4}` and `θ`-Lipschitz with constant
`(16K/s²)Z e^{-s|r|/4}`, `Z=geomZ(s/4)`. On the slab this gives the matrix
factorization `Q_θ(P-x)=f(P)-f(x)` with `Q_θ` the reflected periodization of
`d_θ` (`divKernel_factor`), so that `h(P)-h(x)=(1+εQ_θ)(P-x)`.
-/

namespace SlabHeat3D
open Finset Real Matrix
noncomputable section

/-- The kernel of the divided difference of `symbolOf c` at `θ`. -/
def divKernel (c : ℤ → ℝ) (θ : ℝ) (r : ℤ) : ℝ := -(1/2)*∑' m : ℤ,c m*chebK m.natAbs θ r

theorem mul_exp_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0<t) : x*Real.exp (-t*x) ≤ 1/t := by
  have h := Real.add_one_le_exp (t*x)
  have e : Real.exp (-t*x)*Real.exp (t*x)=1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ ht]
  have p := Real.exp_pos (-t*x)
  nlinarith

theorem abs_tsum_le_of {f g : ℤ → ℝ} (hg : Summable g) (h : ∀ m,|f m| ≤ g m) : |∑' m,f m| ≤ ∑' m,g m := by
  have hf : Summable (fun m => ‖f m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by rw [Real.norm_eq_abs]; exact h m) hg
  have := (norm_tsum_le_tsum_norm hf).trans (Summable.tsum_le_tsum (fun m => by rw [Real.norm_eq_abs]; exact h m) hf hg)
  rwa [Real.norm_eq_abs] at this

variable {c : ℤ → ℝ} {K s : ℝ} (hs : 0<s) (hK : 0 ≤ K) (hdec : ∀ m,|c m| ≤ K*Real.exp (-s*|(m:ℝ)|))

theorem ind_exp_le (m : ℤ) (r : ℤ) (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : ℝ) (hf : 0 ≤ f)
    (hk : |chebK m.natAbs θ r| ≤ f) :
    |chebK m.natAbs θ r| ≤ f*(Real.exp (t*|(m:ℝ)|)*Real.exp (-t*|(r:ℝ)|)) := by
  by_cases h : ((m.natAbs : ℕ) : ℤ) ≤ |r|
  · rw [chebK_zero_of _ _ h,abs_zero]; positivity
  · push_neg at h
    have hr : |(r:ℝ)| ≤ |(m:ℝ)| := by
      have : |r| ≤ |m| := by rw [Int.abs_eq_natAbs m]; omega
      exact_mod_cast this
    have : 1 ≤ Real.exp (t*|(m:ℝ)|)*Real.exp (-t*|(r:ℝ)|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc |chebK m.natAbs θ r| ≤ f*1 := by rw [mul_one]; exact hk
      _ ≤ _ := mul_le_mul_of_nonneg_left this hf

include hs hK hdec in
theorem divTerm_le (θ : ℝ) (r m : ℤ) :
    |c m*chebK m.natAbs θ r| ≤ 4*K/s*Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|) := by
  have am : (0:ℝ) ≤ |(m:ℝ)| := abs_nonneg _
  have k := ind_exp_le m r θ (t:=s/4) (by positivity) (2*|(m:ℝ)|) (by positivity)
    ((chebK_abs _ θ r).trans (le_of_eq (by rw [Nat.cast_natAbs,Int.cast_abs])))
  rw [abs_mul]
  refine (mul_le_mul (hdec m) k (abs_nonneg _) (by positivity)).trans ?_
  have x := mul_exp_le am (by positivity : 0<s/2)
  have e : K*Real.exp (-s*|(m:ℝ)|)*(2*|(m:ℝ)| *(Real.exp (s/4*|(m:ℝ)|)*Real.exp (-(s/4)*|(r:ℝ)|)))=
      2*K*Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)*(|(m:ℝ)| *Real.exp (-(s/2)*|(m:ℝ)|)) := by
    rw [mul_comm (Real.exp (s/4*|(m:ℝ)|))]
    have : Real.exp (-s*|(m:ℝ)|)=Real.exp (-(s/4)*|(m:ℝ)|)*Real.exp (-(s/2)*|(m:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|) := by
      rw [← Real.exp_add,← Real.exp_add]; ring_nf
    rw [this]
    have : Real.exp (-(s/4)*|(m:ℝ)|)*Real.exp (s/4*|(m:ℝ)|)=1 := by rw [← Real.exp_add]; ring_nf; simp
    linear_combination (2*K*|(m:ℝ)| *Real.exp (-(s/2)*|(m:ℝ)|)*Real.exp (-(s/4)*|(r:ℝ)|)*
      Real.exp (-(s/4)*|(m:ℝ)|)) * this
  rw [e]
  calc _ ≤ 2*K*Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)*(1/(s/2)) :=
        mul_le_mul_of_nonneg_left x (by positivity)
    _ = _ := by field_simp; ring

include hs hK hdec in
theorem divTerm_summable (θ : ℝ) (r : ℤ) : Summable (fun m : ℤ => c m*chebK m.natAbs θ r) :=
  Summable.of_norm_bounded (((summable_exp_abs (by positivity : 0<s/4)).mul_left
    (4*K/s*Real.exp (-(s/4)*|(r:ℝ)|)))) fun m => by
      rw [Real.norm_eq_abs]; exact divTerm_le hs hK hdec θ r m

include hs hK hdec in
/-- **The divided-difference kernel decays.** -/
theorem divKernel_abs (θ : ℝ) (r : ℤ) :
    |divKernel c θ r| ≤ 2*K/s*geomZ (s/4)*Real.exp (-(s/4)*|(r:ℝ)|) := by
  unfold divKernel
  have sb := (summable_exp_abs (by positivity : 0<s/4)).mul_left (4*K/s*Real.exp (-(s/4)*|(r:ℝ)|))
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have t : |∑' m : ℤ,c m*chebK m.natAbs θ r| ≤ ∑' m : ℤ,4*K/s*Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|) := by
    exact abs_tsum_le_of sb fun m => divTerm_le hs hK hdec θ r m
  rw [tsum_mul_left] at t
  unfold geomZ
  calc 1/2*|∑' m : ℤ,c m*chebK m.natAbs θ r| ≤ 1/2*(4*K/s*Real.exp (-(s/4)*|(r:ℝ)|)*
        ∑' m : ℤ,Real.exp (-(s/4)*|(m:ℝ)|)) := by gcongr
    _ = _ := by ring

include hs hK hdec in
theorem divTermLip_le (θ θ' : ℝ) (r m : ℤ) :
    |c m*chebK m.natAbs θ r-c m*chebK m.natAbs θ' r| ≤
      32*K/s^2*Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)*|θ-θ'| := by
  have am : (0:ℝ) ≤ |(m:ℝ)| := abs_nonneg _
  rw [← mul_sub,abs_mul]
  have k : |chebK m.natAbs θ r-chebK m.natAbs θ' r| ≤
      2*|(m:ℝ)| ^2*|θ-θ'| *(Real.exp (s/4*|(m:ℝ)|)*Real.exp (-(s/4)*|(r:ℝ)|)) := by
    have l := chebK_lip m.natAbs θ θ' r
    rw [Nat.cast_natAbs,Int.cast_abs] at l
    by_cases h : ((m.natAbs : ℕ) : ℤ) ≤ |r|
    · rw [chebK_zero_of _ _ h,chebK_zero_of _ _ h,sub_zero,abs_zero]; positivity
    · push_neg at h
      have hr : |(r:ℝ)| ≤ |(m:ℝ)| := by
        have : |r| ≤ |m| := by rw [Int.abs_eq_natAbs m]; omega
        exact_mod_cast this
      have : 1 ≤ Real.exp (s/4*|(m:ℝ)|)*Real.exp (-(s/4)*|(r:ℝ)|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc _ ≤ 2*|(m:ℝ)| ^2*|θ-θ'| *1 := by rw [mul_one]; exact l
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  refine (mul_le_mul (hdec m) k (abs_nonneg _) (by positivity)).trans ?_
  have x := mul_exp_le am (by positivity : 0<s/4)
  have x0 : 0 ≤ |(m:ℝ)| *Real.exp (-(s/4)*|(m:ℝ)|) := by positivity
  have x2 : (|(m:ℝ)| *Real.exp (-(s/4)*|(m:ℝ)|))^2 ≤ (1/(s/4))^2 := pow_le_pow_left₀ x0 x 2
  have e : K*Real.exp (-s*|(m:ℝ)|)*(2*|(m:ℝ)| ^2*|θ-θ'| *(Real.exp (s/4*|(m:ℝ)|)*Real.exp (-(s/4)*|(r:ℝ)|)))=
      2*K*|θ-θ'| *Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)*(|(m:ℝ)| *Real.exp (-(s/4)*|(m:ℝ)|))^2 := by
    have : Real.exp (-s*|(m:ℝ)|)*Real.exp (s/4*|(m:ℝ)|)=
        Real.exp (-(s/4)*|(m:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)^2 := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]; ring_nf
    calc _ = 2*K*|θ-θ'| *Real.exp (-(s/4)*|(r:ℝ)|)*|(m:ℝ)| ^2*(Real.exp (-s*|(m:ℝ)|)*Real.exp (s/4*|(m:ℝ)|)) := by ring
      _ = _ := by rw [this]; ring
  rw [e]
  calc _ ≤ 2*K*|θ-θ'| *Real.exp (-(s/4)*|(r:ℝ)|)*Real.exp (-(s/4)*|(m:ℝ)|)*(1/(s/4))^2 :=
        mul_le_mul_of_nonneg_left x2 (by positivity)
    _ = _ := by field_simp; ring

include hs hK hdec in
/-- **The divided-difference kernel is `θ`-Lipschitz.** -/
theorem divKernel_lip (θ θ' : ℝ) (r : ℤ) :
    |divKernel c θ r-divKernel c θ' r| ≤ 16*K/s^2*geomZ (s/4)*Real.exp (-(s/4)*|(r:ℝ)|)*|θ-θ'| := by
  unfold divKernel
  have sb := (summable_exp_abs (by positivity : 0<s/4)).mul_left (32*K/s^2*Real.exp (-(s/4)*|(r:ℝ)|)*|θ-θ'|)
  rw [← mul_sub,← (divTerm_summable hs hK hdec θ r).tsum_sub (divTerm_summable hs hK hdec θ' r),abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have bd (m : ℤ) : |c m*chebK m.natAbs θ r-c m*chebK m.natAbs θ' r| ≤
      32*K/s^2*Real.exp (-(s/4)*|(r:ℝ)|)*|θ-θ'| *Real.exp (-(s/4)*|(m:ℝ)|) := by
    have := divTermLip_le hs hK hdec θ θ' r m; linarith [this]
  have t : |∑' m : ℤ,(c m*chebK m.natAbs θ r-c m*chebK m.natAbs θ' r)| ≤
      ∑' m : ℤ,32*K/s^2*Real.exp (-(s/4)*|(r:ℝ)|)*|θ-θ'| *Real.exp (-(s/4)*|(m:ℝ)|) := by
    exact abs_tsum_le_of sb bd
  rw [tsum_mul_left] at t
  unfold geomZ
  calc 1/2*_ ≤ 1/2*(32*K/s^2*Real.exp (-(s/4)*|(r:ℝ)|)*|θ-θ'| *∑' m : ℤ,Real.exp (-(s/4)*|(m:ℝ)|)) := by gcongr
    _ = _ := by ring

theorem divKernel_even (θ : ℝ) (r : ℤ) : divKernel c θ (-r)=divKernel c θ r := by
  unfold divKernel; simp only [chebK_even]

include hs hK hdec in
theorem divKernel_summable (θ : ℝ) : Summable (fun r => |divKernel c θ r|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (divKernel_abs hs hK hdec θ)
    ((summable_exp_abs (by positivity : 0<s/4)).mul_left _)

include hs hK hdec in
/-- **The symbol of the divided-difference kernel**:
`-2(cosα-cosθ)·symbolOf d_θ α=F(α)-F(θ)`. -/
theorem symbol_divKernel (θ α : ℝ) :
    -2*(cos α-cos θ)*symbolOf (divKernel c θ) α=symbolOf c α-symbolOf c θ := by
  have hcs : Summable (fun m => |c m|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdec ((summable_exp_abs hs).mul_left _)
  set F : ℤ → ℤ → ℝ := fun m r => c m*chebK m.natAbs θ r*cos (r*α)
  have bnd (p : ℤ × ℤ) : ‖Function.uncurry F p‖ ≤
      4*K/s*Real.exp (-(s/4)*|(p.2:ℝ)|)*Real.exp (-(s/4)*|(p.1:ℝ)|) := by
    simp only [Function.uncurry,F,Real.norm_eq_abs,abs_mul]
    have := divTerm_le hs hK hdec θ p.2 p.1
    rw [abs_mul] at this
    have := abs_cos_le_one (p.2*α)
    calc |c p.1| *|chebK p.1.natAbs θ p.2| *|cos (p.2*α)| ≤ |c p.1| *|chebK p.1.natAbs θ p.2| *1 := by gcongr
      _ ≤ _ := by rw [mul_one]; assumption
  have hsum : Summable (Function.uncurry F) := by
    have g := summable_exp_abs (by positivity : 0<s/4)
    have := (g.mul_of_nonneg g (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left (4*K/s)
    refine Summable.of_norm_bounded this fun p => (bnd p).trans (le_of_eq ?_)
    ring
  have inner (m : ℤ) : (∑' r : ℤ,F m r)=c m*chebE m.natAbs α θ := by
    simp only [F,mul_assoc]
    rw [tsum_mul_left,(chebK_hasSum m.natAbs θ α).tsum_eq]
  have swap : symbolOf (divKernel c θ) α=-(1/2)*∑' m : ℤ,c m*chebE m.natAbs α θ := by
    unfold symbolOf divKernel
    have e : (fun r : ℤ => -(1/2)*(∑' m : ℤ,c m*chebK m.natAbs θ r)*cos (r*α))=
        fun r => -(1/2)*∑' m : ℤ,F m r := by
      funext r; simp only [F]; rw [mul_assoc,← tsum_mul_right]
    rw [e,tsum_mul_left,hsum.tsum_comm]
    simp_rw [inner]
  rw [swap]
  have hE (m : ℤ) : (cos α-cos θ)*chebE m.natAbs α θ=cos (m*α)-cos (m*θ) := by
    rw [chebE_identity]
    have (x : ℝ) : cos ((m.natAbs:ℝ)*x)=cos (m*x) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      rcases abs_cases (m:ℝ) with ⟨h,_⟩|⟨h,_⟩
      · rw [h]
      · rw [h,neg_mul,cos_neg]
    rw [this,this]
  unfold symbolOf
  rw [← (summable_mul_cos hcs fun m => m*α).tsum_sub (summable_mul_cos hcs fun m => m*θ)]
  have : (∑' m : ℤ,c m*chebE m.natAbs α θ)=∑' m : ℤ,c m*chebE m.natAbs α θ := rfl
  calc -2*(cos α-cos θ)*(-(1/2)*∑' m : ℤ,c m*chebE m.natAbs α θ)
      = ∑' m : ℤ,(cos α-cos θ)*(c m*chebE m.natAbs α θ) := by rw [tsum_mul_left]; ring
    _ = _ := by
        congr 1; funext m
        rw [show (cos α-cos θ)*(c m*chebE m.natAbs α θ)=c m*((cos α-cos θ)*chebE m.natAbs α θ) by ring,hE]
        ring

end
end SlabHeat3D
