import SlabHeat3D.Bonded.CutUrsell
import SlabHeat3D.ClosedIntervalIntegral

/-! # M3, Lemma st-symbol: the derivative in the quartic coefficient

Paper (proof of Lemma st-symbol): "Both `Σ` and `N₃`, and their first
derivatives in the quartic coefficient, ... the derivative inserting
`-∑_z q_z^4/4` into a two-point cumulant". For every choice of normal
bond strengths, `∂_ε μ_ε(f) = -Cov_ε(f, ∑_z q_z^4/4)` on `0≤ε≤1`.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "J₀" => Set.Icc (0:ℝ) 1

omit [BondWeights n] in
/-- The quartic energy `∑_z q_z^4/4`. -/
def quartE (q : Field n M) : ℝ := ∑ s,q s^4/4

omit [BondWeights n] in
theorem quartE_nonneg (q : Field n M) : 0≤quartE q := by unfold quartE; positivity

omit [BondWeights n] in
theorem quartE_growth : TG (fun x : Ph => quartE x.1) := by
  unfold quartE
  refine Function.HasTemperateGrowth.sum fun s _ => ?_
  have := ((phase_position_temperate s).pow 4).mul (Function.HasTemperateGrowth.const (1/4:ℝ))
  convert this using 1
  funext x; simp only [Pi.mul_apply,Pi.pow_apply]; ring

theorem quart_weight (ν g ε : ℝ) (x : Ph) :
    staticWeight ν g ε 0 1 x=staticWeight ν g 0 0 1 x*Real.exp (-(ε*quartE x.1)) := by
  unfold staticWeight hamiltonian potential quartE
  rw [← Real.exp_add]; congr 1
  have e1 : (∑ s : Site n M,ε*x.1 s^4/4)=ε*∑ s : Site n M,x.1 s^4/4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e0 : (∑ s : Site n M,(0:ℝ)*x.1 s^4/4)=0 := by simp
  simp only [sub_self,zero_mul,add_zero,Finset.sum_add_distrib,e1,zero_div,Finset.sum_const_zero]
  ring

variable {ν g : ℝ} (hν : 0<ν) (hg : 0≤g)

include hν hg in
theorem quart_weight_integrable (ε : ℝ) (he : 0≤ε) {f : Ph → ℝ} (hf : TG f) :
    Integrable (fun x => staticWeight ν g ε 0 1 x*f x) :=
  static_weight_integrable hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ hf

include hν hg in
theorem quart_integral_deriv {f : Ph → ℝ} (hf : TG f) {ε : ℝ} (he : ε ∈ J₀) :
    HasDerivWithinAt (fun e => ∫ x,staticWeight ν g e 0 1 x*f x)
      (∫ x : Ph,staticWeight ν g ε 0 1 x*(-(quartE x.1*f x))) J₀ ε := by
  let E := fun x : Ph => quartE x.1
  have hE : TG E := quartE_growth
  refine closed_interval_integral_deriv (fun t x => staticWeight ν g t 0 1 x*f x)
    (fun t x => staticWeight ν g t 0 1 x*(-(E x*f x)))
    (fun x => staticWeight ν g 0 0 1 x*|E x*f x|)
    (fun t ht => quart_weight_integrable hν hg t ht.1 hf) ?_ ?_ ?_ he
  · have := (quart_weight_integrable hν hg 0 le_rfl (hE.mul hf)).norm
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0≤staticWeight ν g 0 0 1 x from (Real.exp_pos _).le)]
  · intro x t ht
    have d : HasDerivAt (fun r => staticWeight ν g 0 0 1 x*Real.exp (-(r*E x))*f x)
        (staticWeight ν g 0 0 1 x*Real.exp (-(t*E x))*(-(E x*f x))) t := by
      have := (((hasDerivAt_id' t).mul_const (E x)).neg.exp.const_mul
        (staticWeight ν g 0 0 1 x)).mul_const (f x)
      convert this using 1
      simp only [Pi.neg_apply]; ring
    refine (d.hasDerivWithinAt.congr (fun r _ => ?_) ?_).congr_deriv ?_
    · simp only [quart_weight ν g r x,E]
    · simp only [quart_weight ν g t x,E]
    · simp only [quart_weight ν g t x,E]
  · intro x t ht
    dsimp only
    rw [quart_weight ν g t x,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0≤staticWeight ν g 0 0 1 x from (Real.exp_pos _).le),
      abs_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (-(t*E x))≤1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht.1 (quartE_nonneg x.1)))
    have w0 : 0≤staticWeight ν g 0 0 1 x := (Real.exp_pos _).le
    calc staticWeight ν g 0 0 1 x*Real.exp (-(t*E x))*|E x*f x|
        ≤ staticWeight ν g 0 0 1 x*1*|E x*f x| := by gcongr
      _ = _ := by ring

include hν hg in
/-- **`∂_ε μ_ε(f) = -Cov_ε(f, ∑ q^4/4)`.** -/
theorem quart_observable_deriv {f : Ph → ℝ} (hf : TG f) {ε : ℝ} (he : ε ∈ J₀) :
    HasDerivWithinAt (fun e => ∫ x,f x ∂staticLaw ν g e (0 : Field n M) 1)
      (-((∫ x,quartE x.1*f x ∂staticLaw ν g ε 0 1)-
        (∫ x : Ph,quartE x.1 ∂staticLaw ν g ε 0 1)*(∫ x,f x ∂staticLaw ν g ε 0 1))) J₀ ε := by
  have hz (e : ℝ) (h0 : 0≤e) := static_mass_pos (n:=n) (M:=M) hν hg h0 (0 : Field n M) (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩
  have ex (e : ℝ) (h0 : 0≤e) (f : Ph → ℝ) :=
    static_expectation (n:=n) (M:=M) hν hg h0 (0 : Field n M) (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩ f
  have dz : HasDerivWithinAt (fun e => staticMass ν g e (0 : Field n M) 1)
      (∫ x : Ph,staticWeight ν g ε 0 1 x*(-(quartE x.1*1))) J₀ ε := by
    have := quart_integral_deriv (n:=n) (M:=M) hν hg (Function.HasTemperateGrowth.const (1:ℝ)) he
    simp only [mul_one] at this ⊢
    exact this
  have b := (quart_integral_deriv hν hg hf he).div dz (hz ε he.1).ne'
  refine (b.congr (fun t ht => ex t ht.1 f) (ex ε he.1 f)).congr_deriv ?_
  rw [ex ε he.1,ex ε he.1,ex ε he.1]
  have i1 : (∫ x : Ph,staticWeight ν g ε 0 1 x*(-(quartE x.1*f x)))=
      -∫ x : Ph,staticWeight ν g ε 0 1 x*(quartE x.1*f x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  have i2 : (∫ x : Ph,staticWeight ν g ε 0 1 x*(-(quartE x.1*1)))=
      -∫ x : Ph,staticWeight ν g ε 0 1 x*quartE x.1 := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [i1,i2]
  have := hz ε he.1
  unfold staticMass at this ⊢
  field_simp
  ring

end
end SlabHeat3D.Bonded
