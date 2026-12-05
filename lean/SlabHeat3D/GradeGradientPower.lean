import SlabHeat3D.LowerAppellGradient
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

/-- Differentiation of the entire lower projection, including its
constant term. The zero cutoff gives the zero polynomial. -/
theorem lower_gradient_power {b : ℕ} {C : ℝ} (hb : L≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (z : symmetricDegrees J L) :
    (∀ i,energyPartial U⁻¹ i (lowerEvaluation U γ z.val) ∈ phasePolys n M (L-1) ∧
      (L=0 → energyPartial U⁻¹ i (lowerEvaluation U γ z.val)=0) ∧
      Integrable (fun x => ‖energyPartial U⁻¹ i (lowerEvaluation U γ z.val) x‖^2) γ) ∧
    (∑ i,∫ x,‖energyPartial U⁻¹ i (lowerEvaluation U γ z.val) x‖^2 ∂γ)≤
      2*(L:ℝ)*∑ a,‖z.val a‖^2 := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  cases L with
  | zero =>
    have e (i : J) : energyPartial U⁻¹ i (lowerEvaluation U γ z.val)=0 :=
      funext (constant_lower_gradient hν hg he hs γ z.val i)
    simp [e]
  | succ l =>
    have sm := principal_gram_small ((Nat.le_succ l).trans hb) hc small he
    have p (i : J) := lower_evaluation_square hν hg he hs sm (lowerSlice z i)
    simp_rw [lower_appell_gradient hν hg he hs]
    refine ⟨fun i => ⟨lower_evaluation_poly _ _ _,by simp,(p i).1⟩,?_⟩
    refine (sum_le_sum (s:=univ) (fun i _ => (p i).2)).trans ?_
    rw [←mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower_slice_bound z) (by norm_num)

local notation "V" => slabVolume n M
local notation "X" => Fin (L+1) → J

/-- R20 §2 between (174) and (175). The difference of the two
gradients is strictly below the main gradient degree, and its total
Gibbs power has the original volume normalization. -/
theorem grade_gradient_error {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    let e := fun i x => ((L+1:ℕ):ℂ)*energyAppellTensor U γ (fun t => K (slotCons i t)) x -
      energyPartial U⁻¹ i f x
    (∀ i,e i ∈ phasePolys n M (L-1) ∧ (L=0 → e i=0) ∧
      Integrable (fun x => ‖e i x‖^2) γ) ∧
    (∑ i,∫ x,‖e i x‖^2 ∂γ)/V ≤
      (L:ℝ)*(ε*Real.exp (gradeExponent ν g*(((L+1:ℕ):ℝ)+1)^2))^2*
        ((∑ a,‖K a‖^2)/V) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  obtain ⟨z,hz,_,bound⟩ := low_appell_projection hν hg he hs (Nat.lt_succ_self L) hb hc small
    (factorialInput K) (by intro p t; simp only [factorialInput,hk])
  rw [factorial_input_power] at bound
  have eq := gibbs_grade_unique hν hg he hf (appell_residual_grade hν hg he hs K z hz)
  have d (i : J) : (fun x => ((L+1:ℕ):ℂ)*energyAppellTensor U γ (fun t => K (slotCons i t)) x -
      energyPartial U⁻¹ i f x)=energyPartial U⁻¹ i (lowerEvaluation U γ z.val) := by
    funext x
    rw [←energy_tensor_gradient hν hg he hs γ K hk,eq]
    have a := (energy_tensor_growth U γ K).1.differentiable (by simp) x
    have c := (phase_polys_growth (lower_evaluation_poly U γ z.val)).1.differentiable (by simp) x
    unfold energyPartial
    rw [fderiv_sub a c,ContinuousLinearMap.sub_apply,sub_sub_cancel]
  obtain ⟨poly,pow⟩ := lower_gradient_power hν hg he hs ((Nat.le_succ L).trans hb) hc small z
  dsimp only
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨(d i).symm ▸ (poly i).1,(d i).symm ▸ (poly i).2.1,?_⟩
    simp_rw [fun x => congrFun (d i) x]
    exact (poly i).2.2
  · have e (i) (x) := congrFun (d i) x
    simp_rw [e]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ slab_volume_pos.le
    refine (pow.trans (mul_le_mul_of_nonneg_left bound (by positivity))).trans ?_
    have cost := grade_factorial_budget ν g (L+1)
    have h := mul_le_mul_of_nonneg_left cost
      (show 0≤(L:ℝ)*ε^2*(∑ a,‖K a‖^2) by positivity)
    linarith only [h]

end
end SlabHeat3D
