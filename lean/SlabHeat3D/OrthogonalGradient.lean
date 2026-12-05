import SlabHeat3D.GradeGradientPower
import SlabHeat3D.SliceProjection
import SlabHeat3D.GradeGreen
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

local notation "X" => Fin (L+1+1) → J
local notation "j" => ((L+1+1:ℕ):ℂ)

/-- For j ≥ 2 this is j times the low projection of the sliced
Appell tensor minus the derivative of the original low projection. -/
def gradientRemainder (A : Matrix I I ℝ) (d : ℕ) (f : Ph → ℂ) (i : J)
    (p : Ph → ℂ) (x : Ph) := energyPartial A i f x-(d:ℂ)*p x

theorem gradient_remainder_low {b : ℕ} {C : ℝ} (hb : L+1+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {K : X → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t)
    {f p : Ph → ℂ} (hf : IsGibbsGrade U γ K f) (i : J)
    (hp : IsGibbsGrade U γ (fun t => K (slotCons i t)) p) :
    gradientRemainder U⁻¹ (L+1+1) f i p ∈ phasePolys n M L := by
  have e := ((grade_gradient_error hν hg he hs hb hc small K hk hf).1 i).1
  have t := (appell_low_pair hν hg he hs hp (phasePolys n M L).zero_mem).1
  have h := (phasePolys n M L).sub_mem ((phasePolys n M L).smul_mem j t) e
  refine (show gradientRemainder U⁻¹ (L+1+1) f i p =
    j • (energyAppellTensor U γ (fun t => K (slotCons i t))-p) -
      (fun x => j*energyAppellTensor U γ (fun t => K (slotCons i t)) x-
        energyPartial U⁻¹ i f x) by
          funext x; simp only [gradientRemainder,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]; ring) ▸ h

/-- Both mixed products vanish before summing the entries of the
drift matrix. The first pairing is now precisely the one in (174)
at degree j-1. -/
theorem orthogonal_gradient_split {b : ℕ} {C : ℝ} (hb : L+1+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f p q : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f)
    (i r : J) (hp : IsGibbsGrade U γ (fun t => H (slotCons i t)) p)
    (hq : IsGibbsGrade U γ (fun t => K (slotCons r t)) q) :
    let u := gradientRemainder U⁻¹ (L+1+1) a i p
    let v := gradientRemainder U⁻¹ (L+1+1) f r q
    Integrable (fun x => conj (energyPartial U⁻¹ i a x)*energyPartial U⁻¹ r f x) γ ∧
    Integrable (fun x => conj (u x)*v x) γ ∧
    (∫ x,conj (energyPartial U⁻¹ i a x)*energyPartial U⁻¹ r f x ∂γ) =
      j^2*(∫ x,conj (p x)*q x ∂γ)+(∫ x,conj (u x)*v x ∂γ) := by
  intro u v
  have hu : u ∈ phasePolys n M L := gradient_remainder_low hν hg he hs hb hc small hh ha i hp
  have hv : v ∈ phasePolys n M L := gradient_remainder_low hν hg he hs hb hc small hk hf r hq
  have ip := grade_growth hp
  have iq := grade_growth hq
  have iu := phase_polys_growth hu
  have iv := phase_polys_growth hv
  have A := (tempered_pair_integrable hν hg he ip iq).const_mul (j^2)
  have B := (tempered_pair_integrable hν hg he iu iq).const_mul j
  have D' := (tempered_pair_integrable hν hg he ip iv).const_mul j
  have E := tempered_pair_integrable hν hg he iu iv
  have zero₁ := (hq.2 hu).2
  have zero₂ : (∫ x,conj (p x)*v x ∂γ)=0 := by
    have e := congrArg (starRingEnd ℂ) (hp.2 hv).2
    simpa only [←integral_conj,map_mul,starRingEnd_self_apply,mul_comm,map_zero] using e
  have e (x : Ph) : conj (energyPartial U⁻¹ i a x)*energyPartial U⁻¹ r f x =
      j^2*(conj (p x)*q x)+j*(conj (u x)*q x)+j*(conj (p x)*v x)+conj (u x)*v x := by
    dsimp only [u,v,gradientRemainder]
    rw [map_sub,map_mul,map_natCast]
    ring
  simp_rw [e]
  refine ⟨((A.add B).add D').add E,E,?_⟩
  rw [integral_add (by exact (A.add B).add D') E,integral_add (by exact A.add B) D',integral_add A B,
    integral_const_mul,integral_const_mul,integral_const_mul,zero₁,zero₂,mul_zero,add_zero,add_zero]

end
end SlabHeat3D
