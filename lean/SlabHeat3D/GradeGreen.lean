import SlabHeat3D.InteractingGreen
import SlabHeat3D.GradeGrowth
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

/-- Complex representative of the equilibrium differential expression
used in OnGenerator. -/
def equilibriumAction (ν g ε : ℝ) (f : Ph → ℂ) (x : Ph) :=
  (generator ν g ε 0 (Complex.re ∘ f) x:ℂ) +
  (generator ν g ε 0 (Complex.im ∘ f) x:ℂ)*Complex.I

def energyGradientPair (B A : Matrix I I ℝ) (a f : Ph → ℂ) (x : Ph) :=
  ∑ j,∑ i,(energyDriftMatrix B j i:ℂ)*
    (conj (energyPartial A i a x)*energyPartial A j f x)

private def realPair (B A : Matrix I I ℝ) (a f : Ph → ℝ) (x : Ph) :=
  ∑ j,∑ i,energyDriftMatrix B j i*(energyPartial A i a x*energyPartial A j f x)

private theorem real_growth (B A : Matrix I I ℝ) {a f : Ph → ℝ} (ha : TG a) (hf : TG f) :
    TG (realPair B A a f) := by
  apply Function.HasTemperateGrowth.sum; intro j _
  apply Function.HasTemperateGrowth.sum; intro i _
  exact (Function.HasTemperateGrowth.const _).mul
    ((phase_direction_temperate ha _).mul (phase_direction_temperate hf _))

omit [NeZero M] in
private theorem combine {m : Measure Ph} {z : Ph → ℂ} {r s t u : Ph → ℝ}
    (hr : Integrable r m) (hs' : Integrable s m) (ht : Integrable t m) (hu : Integrable u m)
    (er : ∀ x,(z x).re=r x+s x) (ei : ∀ x,(z x).im=t x-u x) :
    Integrable z m ∧ (∫ x,z x ∂m) =
      (((∫ x,r x ∂m)+(∫ x,s x ∂m):ℝ):ℂ)+
      (((∫ x,t x ∂m)-(∫ x,u x ∂m):ℝ):ℂ)*Complex.I := by
  have eq : z=fun x => ((r x+s x:ℝ):ℂ)+((t x-u x:ℝ):ℂ)*Complex.I := by
    funext x; rw [←er,←ei,Complex.re_add_im]
  have h₁ : Integrable (fun x => ((r x+s x:ℝ):ℂ)) m := (hr.add hs').ofReal
  have h₂ : Integrable (fun x => ((t x-u x:ℝ):ℂ)*Complex.I) m :=
    (ht.sub hu).ofReal.mul_const _
  rw [eq,integral_add h₁ h₂,integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,integral_add hr hs',integral_sub ht hu]
  exact ⟨h₁.add h₂,rfl⟩

/-- R20 §2 before (175), sesquilinear version with conjugation on
the left. Both integrals are genuine Gibbs pairings. -/
theorem equilibrium_gradient_pair {a f : Ph → ℂ} (ha : TG a) (hf : TG f) :
    Integrable (fun x => conj (a x)*equilibriumAction ν g ε f x) γ ∧
    Integrable (energyGradientPair U U⁻¹ a f) γ ∧
    (∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ) =
      ∫ x,energyGradientPair U U⁻¹ a f x ∂γ := by
  have ar : TG (Complex.re ∘ a) := Complex.reCLM.hasTemperateGrowth.comp ha
  have ai : TG (Complex.im ∘ a) := Complex.imCLM.hasTemperateGrowth.comp ha
  have fr : TG (Complex.re ∘ f) := Complex.reCLM.hasTemperateGrowth.comp hf
  have fi : TG (Complex.im ∘ f) := Complex.imCLM.hasTemperateGrowth.comp hf
  have lhs {b g' : Ph → ℝ} (hb : TG b) (ht : TG g') :
      Integrable (fun x => b x*generator ν g ε 0 g' x) γ :=
    (physical_temperate_integrable hν hg he
      (hb.mul (physical_trial_generator_temperate ν g ε 0 ht))).1
  have rhs {b g' : Ph → ℝ} (hb : TG b) (ht : TG g') :=
    (physical_temperate_integrable hν hg he (real_growth U U⁻¹ hb ht)).1
  have eq {b g' : Ph → ℝ} (hb : TG b) (ht : TG g') :
      (∫ x,b x*generator ν g ε 0 g' x ∂γ)=∫ x,realPair U U⁻¹ b g' x ∂γ := by
    rw [interacting_green hν hg he hb ht]
    exact integral_congr_ae (ae_of_all _ fun x => (physical_gradient_matrix hν hg he hs b g' x).symm)
  obtain ⟨hl,el⟩ := combine (z:=fun x => conj (a x)*equilibriumAction ν g ε f x)
    (lhs ar fr) (lhs ai fi) (lhs ar fi) (lhs ai fr)
    (by intro x; simp [equilibriumAction]) (by intro x; simp [equilibriumAction,sub_eq_add_neg])
  have comp {b : Ph → ℂ} (hb : TG b) (i : J) (x : Ph) :
      (energyPartial U⁻¹ i b x).re=energyPartial U⁻¹ i (Complex.re ∘ b) x ∧
      (energyPartial U⁻¹ i b x).im=energyPartial U⁻¹ i (Complex.im ∘ b) x :=
    ⟨energy_partial_component hb _ _ Complex.reCLM x,energy_partial_component hb _ _ Complex.imCLM x⟩
  obtain ⟨hr,er⟩ := combine (z:=energyGradientPair U U⁻¹ a f)
    (rhs ar fr) (rhs ai fi) (rhs ar fi) (rhs ai fr)
    (by intro x; simp [-Fintype.sum_sum_type,energyGradientPair,realPair,Complex.re_sum,comp ha,comp hf,mul_add,sum_add_distrib])
    (by intro x; simp [-Fintype.sum_sum_type,energyGradientPair,realPair,Complex.im_sum,comp ha,comp hf,sub_eq_add_neg,
      mul_add,sum_add_distrib,sum_neg_distrib])
  rw [eq ar fr,eq ai fi,eq ar fi,eq ai fr] at el
  exact ⟨hl,hr,el.trans er.symm⟩

theorem orthogonal_generator_pair {H : (Fin (k+1) → J) → ℂ} {K : (Fin (l+1) → J) → ℂ}
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    Integrable (fun x => conj (a x)*equilibriumAction ν g ε f x) γ ∧
    Integrable (energyGradientPair U U⁻¹ a f) γ ∧
    (∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ) =
      ∫ x,energyGradientPair U U⁻¹ a f x ∂γ :=
  equilibrium_gradient_pair hν hg he hs (grade_growth ha) (grade_growth hf)

end
end SlabHeat3D
