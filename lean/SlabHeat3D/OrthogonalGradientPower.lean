import SlabHeat3D.OrthogonalGradient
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

local notation "V" => slabVolume n M
local notation "X" => Fin (L+1+1) → J
local notation "d" => (L+1+1:ℕ)
local notation "R" => Real.exp (gradeExponent ν g*((d:ℝ)+1)^2)

private theorem power_sub {p q r : Ph → ℂ} (k : ℕ)
    (hp : Integrable (fun x => ‖p x‖^2) γ) (hq : Integrable (fun x => ‖q x‖^2) γ)
    (hr : Integrable (fun x => ‖r x‖^2) γ) (e : ∀ x,r x=k*p x-q x) :
    testPower ν g ε r ≤ 2*(k:ℝ)^2*testPower ν g ε p+2*testPower ν g ε q := by
  have h (x) : ‖r x‖^2≤2*(k:ℝ)^2*‖p x‖^2+2*‖q x‖^2 := by
    rw [e]
    have a := norm_sub_le ((k:ℂ)*p x) (q x)
    rw [norm_mul,Complex.norm_natCast] at a
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) a 2,sq_nonneg ((k:ℝ)*‖p x‖-‖q x‖)]
  have a := hp.const_mul (2*(k:ℝ)^2)
  have b := hq.const_mul 2
  have t := integral_mono hr (show Integrable (fun x => 2*(k:ℝ)^2*‖p x‖^2+2*‖q x‖^2) γ from a.add b) h
  rw [integral_add a b,integral_const_mul,integral_const_mul] at t
  unfold testPower
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right t slab_volume_pos.le

/-- Simultaneous Gibbs bound for the entire remainder vector in
orthogonal_gradient_split, with the same highest-degree condition. -/
theorem orthogonal_gradient_power {b : ℕ} {C : ℝ} (hb : d≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    ∃ p : J → Ph → ℂ,
      (∀ i,IsGibbsGrade U γ (fun t => K (slotCons i t)) (p i) ∧
        Integrable (fun x => ‖gradientRemainder U⁻¹ d f i (p i) x‖^2) γ) ∧
      (∑ i,testPower ν g ε (gradientRemainder U⁻¹ d f i (p i))) ≤
        (2*(d:ℝ)^2+2*((L+1:ℕ):ℝ))*(ε*R)^2*((∑ t,‖K t‖^2)/V) := by
  obtain ⟨p,hp,bp⟩ := slice_projection_power hν hg he hs hb hc small K hk
  obtain ⟨he',be⟩ := grade_gradient_error hν hg he hs hb hc small K hk hf
  let a := fun i => energyAppellTensor U γ (fun t => K (slotCons i t))
  let e := fun i x => (d:ℂ)*a i x-energyPartial U⁻¹ i f x
  let r := fun i => gradientRemainder U⁻¹ d f i (p i)
  have hr (i) : Integrable (fun x => ‖r i x‖^2) γ := by
    have t := phase_polys_growth (gradient_remainder_low hν hg he hs hb hc small hk hf i (hp i).1)
    exact (complex_square_real (tempered_pair_integrable hν hg he t t)).1
  have le (i) : testPower ν g ε (r i) ≤
      2*(d:ℝ)^2*testPower ν g ε (a i-p i)+2*testPower ν g ε (e i) := by
    apply power_sub d (hp i).2 (he' i).2.2 (hr i)
    intro x
    simp only [r,gradientRemainder,Pi.sub_apply]
    ring
  have v : 0<V := slab_volume_pos
  have bp' : (∑ i,testPower ν g ε (a i-p i)) ≤ (ε*R)^2*((∑ t,‖K t‖^2)/V) := by
    refine bp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have g0 : 0≤gradeExponent ν g := by unfold gradeExponent; positivity
    have s : Real.exp (gradeExponent ν g*(((L+1:ℕ):ℝ)+1)^2)≤R := by
      apply Real.exp_le_exp.mpr
      gcongr
      omega
    have t := (grade_factorial_budget ν g (L+1)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le s 2)
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg ε)]
  have be' : (∑ i,testPower ν g ε (e i))≤
      ((L+1:ℕ):ℝ)*(ε*R)^2*((∑ t,‖K t‖^2)/V) := by
    unfold testPower
    rw [←sum_div]
    exact be
  refine ⟨p,fun i => ⟨(hp i).1,hr i⟩,(sum_le_sum (s:=univ) (fun i _ => le i)).trans ?_⟩
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left bp' (by positivity : 0≤2*(d:ℝ)^2))
    (mul_le_mul_of_nonneg_left be' (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

end
end SlabHeat3D
