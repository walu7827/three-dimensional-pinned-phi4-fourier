import SlabHeat3D.TailGramError
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "d" => (L+1+1:ℕ)
local notation "Y" => Fin d → J
local notation "G" => gradeGradientCost ν g (L+1)

private theorem positive_tail {b : ℕ} {C : ℝ} (hb : d≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : Y → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    ‖(∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)-
      (Nat.factorial d:ℂ)*slicedDrift U U⁻¹ ε H K‖≤
      (Nat.factorial d:ℝ)*(ε^2*Real.exp (C*((b:ℝ)+1)^4))*(cLength H*cLength K) := by
  have sm := drift_small hg hc he small
  obtain ⟨p,q,hp,hq,err⟩ := generator_slice_estimate hν hg he hs hb sm hh hk ha hf
  have t := slice_gram_error hν hg he hs hb sm H K hk hp hq
  have a₁ := drift_budget hg hb hc
  have fac : (1:ℝ)≤Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have gp := grade_gradient_cost_nonneg ν g (L+1)
  have len : 0≤cLength H*cLength K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((d:ℂ)^2*slicePair U γ p q) _).trans
    ((add_le_add err t).trans ?_)
  have h := mul_le_mul_of_nonneg_left a₁
    (show 0≤(Nat.factorial d:ℝ)*ε^2*(cLength H*cLength K) from
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) len)
  have e := mul_le_mul_of_nonneg_right fac
    (show 0≤F*(ε^2*G)*(cLength H*cLength K) from
      mul_nonneg (mul_nonneg fp (mul_nonneg (sq_nonneg _) gp)) len)
  linarith only [h,e]

/-- When differentiation leaves no legs the same contraction is
exact. There are no pairs in the empty label set. -/
theorem empty_tail_drift {b : ℕ} {C : ℝ} (hb : 1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : (Fin 1 → J) → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t)
    (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    (∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)=slicedDrift U U⁻¹ ε H K := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  letI : IsEmpty (LegPair 0) := ⟨fun s => by
    have c := s.val.card_le_univ
    rw [leg_pair_card,Fintype.card_fin] at c
    omega⟩
  have e {Z : (Fin 1 → J) → ℂ} (hz : ∀ p t,Z (slotPerm p t)=Z t)
      {z : Ph → ℂ} (hz' : IsGibbsGrade U γ Z z) (i : J) :
      energyPartial U⁻¹ i z=energyTop U (headSlices Z i) := by
    have h := ((grade_gradient_error hν hg he hs (L:=0) hb (grade_cost_le_twice ν g)
      (drift_small hg hc he small) Z hz hz').1 i).2.1 rfl
    rw [←(constant_appell_grade U γ _).1]
    funext x
    have t := congrFun h x
    simp only [Nat.zero_add,Nat.cast_one,one_mul,Pi.zero_apply,sub_eq_zero] at t
    exact t.symm
  rw [(orthogonal_generator_pair hν hg he hs ha hf).2.2]
  unfold energyGradientPair
  simp_rw [e hh ha,e hk hf]
  have hi (i r) := tempered_pair_integrable hν hg he
    (show TG (energyTop U (headSlices H i)) by rw [(constant_appell_grade U γ _).2]; exact Function.HasTemperateGrowth.const _)
    (show TG (energyTop U (headSlices K r)) by rw [(constant_appell_grade U γ _).2]; exact Function.HasTemperateGrowth.const _)
  rw [(integrate_array_pair B _ _ hi).2]
  simp only [constant_grade_pair,slicedDrift,tailForm,tailApprox,sum_of_isEmpty,mul_zero,
    sub_zero,Nat.zero_add,Nat.cast_one,one_mul]

theorem sliced_drift_estimate {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    ‖(∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)-
      ((k+1).factorial:ℂ)*slicedDrift U U⁻¹ ε H K‖≤
      ((k+1).factorial:ℝ)*(ε^2*Real.exp (C*((b:ℝ)+1)^4))*(cLength H*cLength K) := by
  cases k with
  | zero =>
    rw [empty_tail_drift hν hg he hs hb hc small hh hk ha hf]
    simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul,sub_self,norm_zero]
    unfold cLength
    positivity
  | succ l => exact positive_tail hν hg he hs hb hc small hh hk ha hf

end
end SlabHeat3D
