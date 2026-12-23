import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# M4: the penalty sum of pr:dir-energy

directional.tex, proof of Proposition pr:dir-energy:
> for `i>k` Lemma le:gr-sum gives `s_iV_i+(1-δ_1)L_i≤(1+δ_1)L_{i-1}+B_*η_*`, `L_i≤Cj_iV_i`.
> Ignoring additive errors, `L_{k+h-1}^{1/2}≤L_k^{1/2}C_1^h exp(-∑_{i=1}^{h-1}(7/5)^{i-1})`, and
> passing to `s_{k+h}∫‖Z_{k+h}‖` costs a further `C√(B_*s_{k+h})=C√(B_*j_{k+h})exp((7/5)^{h-1})`.
> Since `7/5<2` these terms are summable in `h`. The additive errors are iterated separately.

with `s_{k+h}=j_{k+h}exp(2(7/5)^{h-1})` (technical.tex). Indices here are `h` for level `k+h`,
`ℓ h=L_{k+h}`, `v h=V_{k+h}`, and `∫‖Z‖≤√(B_*V)` by Cauchy–Schwarz.
-/

namespace SlabHeat3D.FiniteMin
open Finset

/-- The penalty `s_{k+h}=j_{k+h}e^{2ρ^{h-1}}`, `ρ=7/5`. -/
noncomputable def penS (j : ℕ → ℝ) (h : ℕ) : ℝ := j h*Real.exp (2*(7/5:ℝ)^(h-1))

theorem sqrt_two_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (2*x+y) ≤ Real.sqrt 2*(Real.sqrt x+Real.sqrt y) := by
  rw [← Real.sqrt_mul_self (by positivity : 0 ≤ Real.sqrt 2*(Real.sqrt x+Real.sqrt y))]
  refine Real.sqrt_le_sqrt ?_
  have h2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hx' := Real.mul_self_sqrt hx
  have hy' := Real.mul_self_sqrt hy
  have : 0 ≤ Real.sqrt x*Real.sqrt y := by positivity
  nlinarith [sq_nonneg (Real.sqrt x-Real.sqrt y)]

/-- **One penalized level.** From `s v+(1-δ)ℓ_h≤(1+δ)ℓ_{h-1}+e`, `ℓ_h≤Cjv` (`δ≤1`):
`√ℓ_h≤√(2C)e^{-ρ^{h-1}}(√ℓ_{h-1}+√e)` and `s√(Bv)≤√(2Bj)e^{ρ^{h-1}}(√ℓ_{h-1}+√e)`. -/
theorem penalty_step {j : ℕ → ℝ} {C δ e B : ℝ} (hC : 0 ≤ C) (hδ1 : δ ≤ 1) (he : 0 ≤ e)
    (hB : 0 ≤ B) {h : ℕ} (hj : 0 < j h) {ℓ1 ℓ0 v : ℝ} (hℓ1 : 0 ≤ ℓ1) (hℓ0 : 0 ≤ ℓ0)
    (hrec : penS j h*v+(1-δ)*ℓ1 ≤ (1+δ)*ℓ0+e) (hL : ℓ1 ≤ C*j h*v) :
    Real.sqrt ℓ1 ≤ Real.sqrt (2*C)*Real.exp (-(7/5:ℝ)^(h-1))*(Real.sqrt ℓ0+Real.sqrt e) ∧
      penS j h*Real.sqrt (B*v) ≤
        Real.sqrt (2*B*j h)*Real.exp ((7/5:ℝ)^(h-1))*(Real.sqrt ℓ0+Real.sqrt e) := by
  set ρ := (7/5:ℝ)^(h-1)
  have hE : 0 < Real.exp (2*ρ) := Real.exp_pos _
  have hs : 0 < penS j h := mul_pos hj hE
  have hsv : penS j h*v ≤ 2*ℓ0+e := by nlinarith
  have hsq := sqrt_two_add_le hℓ0 he
  have hexp : Real.exp (2*ρ)=Real.exp ρ*Real.exp ρ := by rw [← Real.exp_add]; ring_nf
  constructor
  · -- `ℓ_1≤Ce^{-2ρ}(2ℓ_0+e)`
    have h1 : ℓ1 ≤ C*Real.exp (-ρ)*Real.exp (-ρ)*(2*ℓ0+e) := by
      have : ℓ1*Real.exp (2*ρ) ≤ C*(2*ℓ0+e) := by
        calc ℓ1*Real.exp (2*ρ) ≤ C*j h*v*Real.exp (2*ρ) := mul_le_mul_of_nonneg_right hL hE.le
          _ = C*(penS j h*v) := by unfold penS; ring
          _ ≤ C*(2*ℓ0+e) := mul_le_mul_of_nonneg_left hsv hC
      have hinv : Real.exp (-ρ)*Real.exp (-ρ)*Real.exp (2*ρ)=1 := by
        rw [← Real.exp_add,← Real.exp_add,show -ρ+-ρ+2*ρ=0 by ring,Real.exp_zero]
      nlinarith [Real.exp_pos (-ρ)]
    calc Real.sqrt ℓ1 ≤ Real.sqrt (C*Real.exp (-ρ)*Real.exp (-ρ)*(2*ℓ0+e)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt C*Real.exp (-ρ)*Real.sqrt (2*ℓ0+e) := by
          rw [Real.sqrt_mul (by positivity),mul_assoc C,Real.sqrt_mul hC,Real.sqrt_mul_self (Real.exp_pos _).le]
      _ ≤ Real.sqrt C*Real.exp (-ρ)*(Real.sqrt 2*(Real.sqrt ℓ0+Real.sqrt e)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by rw [Real.sqrt_mul (by norm_num) C]; ring
  · calc penS j h*Real.sqrt (B*v) = Real.sqrt (B*penS j h)*Real.sqrt (penS j h*v) := by
          rw [← Real.sqrt_mul (by positivity),
            show B*penS j h*(penS j h*v)=(penS j h*penS j h)*(B*v) by ring,
            Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self hs.le]
      _ ≤ Real.sqrt (B*penS j h)*(Real.sqrt 2*(Real.sqrt ℓ0+Real.sqrt e)) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsv).trans hsq) (Real.sqrt_nonneg _)
      _ = _ := by
          have : B*penS j h=(2*B*j h)/2*(Real.exp ρ*Real.exp ρ) := by unfold penS; rw [hexp]; ring
          rw [this,Real.sqrt_mul (by positivity),Real.sqrt_mul_self (Real.exp_pos _).le,
            Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
          have h2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp

/-- **Iterating the square roots.** If `u_h≤Ke^{-ρ^{h-1}}(u_{h-1}+ε)` for `1≤h≤H` (`K,ε≥0`), then
`u_h≤K^he^{-∑_{i<h}ρ^i}u_0+εh·max(1,K)^h`. -/
theorem penalty_iter {u : ℕ → ℝ} {K ε : ℝ} {H : ℕ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hrec : ∀ h,1 ≤ h → h ≤ H → u h ≤ K*Real.exp (-(7/5:ℝ)^(h-1))*(u (h-1)+ε)) :
    ∀ h ≤ H,u h ≤ K^h*Real.exp (-∑ i ∈ range h,(7/5:ℝ)^i)*u 0+ε*h*(max 1 K)^h := by
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
    intro hH
    have ih' := ih (by omega)
    have hr := hrec (h+1) (by omega) hH
    simp only [Nat.add_sub_cancel] at hr
    set M := max 1 K
    have hM1 : 1 ≤ M := le_max_left _ _
    have hKM : K ≤ M := le_max_right _ _
    have hMh : 1 ≤ M^h := one_le_pow₀ hM1
    have he1 : Real.exp (-(7/5:ℝ)^h) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hep := Real.exp_pos (-(7/5:ℝ)^h)
    have hsum : Real.exp (-∑ i ∈ range (h+1),(7/5:ℝ)^i)=
        Real.exp (-(7/5:ℝ)^h)*Real.exp (-∑ i ∈ range h,(7/5:ℝ)^i) := by
      rw [sum_range_succ,← Real.exp_add]; ring_nf
    calc u (h+1) ≤ K*Real.exp (-(7/5:ℝ)^h)*(u h+ε) := hr
      _ ≤ K*Real.exp (-(7/5:ℝ)^h)*(K^h*Real.exp (-∑ i ∈ range h,(7/5:ℝ)^i)*u 0+ε*h*M^h+ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K^(h+1)*Real.exp (-∑ i ∈ range (h+1),(7/5:ℝ)^i)*u 0+
            K*Real.exp (-(7/5:ℝ)^h)*(ε*(h*M^h+1)) := by rw [hsum]; ring
      _ ≤ K^(h+1)*Real.exp (-∑ i ∈ range (h+1),(7/5:ℝ)^i)*u 0+ε*((h+1:ℕ):ℝ)*M^(h+1) := by
          refine add_le_add le_rfl ?_
          have hx : 0 ≤ ε*(h*M^h+1) := by positivity
          calc K*Real.exp (-(7/5:ℝ)^h)*(ε*(h*M^h+1)) ≤ M*1*(ε*(h*M^h+1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hKM he1 hep.le (by linarith)) hx
            _ ≤ M*(ε*(h*M^h+M^h)) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε) (by linarith)
            _ = _ := by push_cast; ring

/-- `∑_{i<h}ρ^i=(ρ^h-1)/(ρ-1)` with `ρ=7/5`: so `ρ^h-∑_{i<h}ρ^i=5/2-(3/2)ρ^h`. This is where
`7/5<2` enters. -/
theorem penalty_exponent (h : ℕ) : (7/5:ℝ)^h-∑ i ∈ range h,(7/5:ℝ)^i=5/2-(3/2)*(7/5:ℝ)^h := by
  have := geom_sum_eq (show (7/5:ℝ) ≠ 1 by norm_num) h
  rw [this]; ring

/-- **Summability.** For every `w≥0`, `∑_h(h+1)w^he^{-(3/2)ρ^h}<∞` (`ρ=7/5>1`). -/
theorem penalty_summable (w : ℝ) (hw : 0 ≤ w) :
    Summable fun h : ℕ => ((h:ℝ)+1)*w^h*Real.exp (-(3/2)*(7/5:ℝ)^h) := by
  rcases hw.lt_or_eq with hw | hw
  · refine summable_of_ratio_test_tendsto_lt_one (l:=0) zero_lt_one
      (Filter.Eventually.of_forall fun h => by positivity) ?_
    have hr : ∀ h : ℕ,‖((((h+1:ℕ):ℝ)+1)*w^(h+1)*Real.exp (-(3/2)*(7/5:ℝ)^(h+1)))‖/
        ‖(((h:ℝ)+1)*w^h*Real.exp (-(3/2)*(7/5:ℝ)^h))‖=
        (((h:ℝ)+2)/((h:ℝ)+1))*(w*Real.exp (-(3/5)*(7/5:ℝ)^h)) := by
      intro h
      rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
      have e : Real.exp (-(3/2)*(7/5:ℝ)^(h+1))=Real.exp (-(3/2)*(7/5:ℝ)^h)*Real.exp (-(3/5)*(7/5:ℝ)^h) := by
        rw [← Real.exp_add,pow_succ]; ring_nf
      rw [e]; push_cast
      field_simp
      ring
    simp_rw [hr]
    have h1 : Filter.Tendsto (fun h : ℕ => ((h:ℝ)+2)/((h:ℝ)+1)) Filter.atTop (nhds 1) := by
      have : (fun h : ℕ => ((h:ℝ)+2)/((h:ℝ)+1))=fun h : ℕ => 1+1/((h:ℝ)+1) := by
        funext h; field_simp; ring
      rw [this]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
      simpa using this
    have h2 : Filter.Tendsto (fun h : ℕ => w*Real.exp (-(3/5)*(7/5:ℝ)^h)) Filter.atTop (nhds 0) := by
      have hp : Filter.Tendsto (fun h : ℕ => (3/5)*(7/5:ℝ)^h) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 7/5)).const_mul_atTop (by norm_num)
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul w
      simpa [Function.comp_def,neg_mul] using this
    simpa using h1.mul h2
  · subst hw
    refine summable_of_ne_finset_zero (s:={0}) fun h hh => ?_
    have : h ≠ 0 := by simpa using hh
    simp [zero_pow this]

/-- **The penalized levels.** Under the two inequalities of le:gr-sum on levels `1≤h≤H`
(`δ≤1`), with `K=√(2C)` and `M=max(1,K)`:
`s_h√(Bv_h)≤√(2Bj_h)(K^{h-1}e^{5/2-(3/2)ρ^{h-1}}√ℓ_0+e^{ρ^{h-1}}hM^h√e)`.
The first term is summable in `h` (`penalty_summable`); the second carries the additive error. -/
theorem penalty_levels {j : ℕ → ℝ} {C δ e B : ℝ} {H : ℕ} (hC : 0 ≤ C) (hδ1 : δ ≤ 1) (he : 0 ≤ e)
    (hB : 0 ≤ B) {ℓ v : ℕ → ℝ} (hj : ∀ h,1 ≤ h → h ≤ H → 0 < j h) (hℓ : ∀ h,0 ≤ ℓ h)
    (hrec : ∀ h,1 ≤ h → h ≤ H → penS j h*v h+(1-δ)*ℓ h ≤ (1+δ)*ℓ (h-1)+e)
    (hL : ∀ h,1 ≤ h → h ≤ H → ℓ h ≤ C*j h*v h) :
    ∀ h,1 ≤ h → h ≤ H → penS j h*Real.sqrt (B*v h) ≤ Real.sqrt (2*B*j h)*
      (Real.sqrt (2*C)^(h-1)*Real.exp (5/2-(3/2)*(7/5:ℝ)^(h-1))*Real.sqrt (ℓ 0)+
        Real.exp ((7/5:ℝ)^(h-1))*(h*(max 1 (Real.sqrt (2*C)))^h*Real.sqrt e)) := by
  set K := Real.sqrt (2*C)
  set M := max 1 K
  have step := fun h (h1 : 1 ≤ h) (hH : h ≤ H) =>
    penalty_step (j:=j) (B:=B) hC hδ1 he hB (hj h h1 hH) (hℓ h) (hℓ (h-1)) (hrec h h1 hH) (hL h h1 hH)
  have it := penalty_iter (u:=fun h => Real.sqrt (ℓ h)) (K:=K) (ε:=Real.sqrt e) (H:=H) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (fun h h1 hH => (step h h1 hH).1)
  intro h h1 hH
  have hT := (step h h1 hH).2
  have hu := it (h-1) (by omega)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hexp := penalty_exponent (h-1)
  refine hT.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hcomb : Real.exp ((7/5:ℝ)^(h-1))*Real.exp (-∑ i ∈ range (h-1),(7/5:ℝ)^i)=
      Real.exp (5/2-(3/2)*(7/5:ℝ)^(h-1)) := by
    rw [← Real.exp_add,← hexp]; ring_nf
  have herr : Real.sqrt e*((h-1:ℕ):ℝ)*M^(h-1)+Real.sqrt e ≤ (h:ℝ)*M^h*Real.sqrt e := by
    have hMh : M^(h-1) ≤ M^h := pow_le_pow_right₀ hM1 (by omega)
    have h1' : 1 ≤ M^(h-1) := one_le_pow₀ hM1
    have hc : ((h-1:ℕ):ℝ)=(h:ℝ)-1 := by rw [Nat.cast_sub h1]; simp
    rw [hc]
    have hse := Real.sqrt_nonneg e
    have : ((h:ℝ)-1)*M^(h-1)+1 ≤ (h:ℝ)*M^h := by
      have : (1:ℝ) ≤ h := by exact_mod_cast h1
      nlinarith
    nlinarith
  calc Real.exp ((7/5:ℝ)^(h-1))*(Real.sqrt (ℓ (h-1))+Real.sqrt e)
      ≤ Real.exp ((7/5:ℝ)^(h-1))*(K^(h-1)*Real.exp (-∑ i ∈ range (h-1),(7/5:ℝ)^i)*Real.sqrt (ℓ 0)+
          Real.sqrt e*((h-1:ℕ):ℝ)*M^(h-1)+Real.sqrt e) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = K^(h-1)*(Real.exp ((7/5:ℝ)^(h-1))*Real.exp (-∑ i ∈ range (h-1),(7/5:ℝ)^i))*Real.sqrt (ℓ 0)+
          Real.exp ((7/5:ℝ)^(h-1))*(Real.sqrt e*((h-1:ℕ):ℝ)*M^(h-1)+Real.sqrt e) := by ring
    _ ≤ _ := by
        rw [hcomb]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le)

end SlabHeat3D.FiniteMin
