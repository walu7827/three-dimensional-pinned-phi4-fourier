import SlabHeat3D.GradeParts
import SlabHeat3D.TrialCombination
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


private theorem generator_diff {a b : Ph → ℝ} (ha : TG a) (hb : TG b)
    (ν g ε : ℝ) (x : Ph) :
    generator ν g ε 0 (fun y => a y-b y) x=generator ν g ε 0 a x-generator ν g ε 0 b x := by
  have h : ∀ i : Fin 2,TG (![a,b] i) := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using
    trial_sum_generator ν g ε 0 univ ![1,-1] h x

theorem action_diff {a b : Ph → ℂ} (ha : TG a) (hb : TG b) (ν g ε : ℝ) :
    equilibriumAction ν g ε (a-b)=equilibriumAction ν g ε a-equilibriumAction ν g ε b := by
  have r := generator_diff (Complex.reCLM.hasTemperateGrowth.comp ha)
    (Complex.reCLM.hasTemperateGrowth.comp hb) ν g ε
  have i := generator_diff (Complex.imCLM.hasTemperateGrowth.comp ha)
    (Complex.imCLM.hasTemperateGrowth.comp hb) ν g ε
  funext x
  simp only [equilibriumAction,Function.comp_def,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  simp only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply] at r i
  rw [r,i,Complex.ofReal_sub,Complex.ofReal_sub]; ring

theorem action_top (B A : Matrix I I ℝ) (inv : A*B=1)
    (K : symmetricTensors J (k+1)) (ν g ε : ℝ) :
    equilibriumAction ν g ε (energyTop B K.val)=equilibriumAction ν g 0 (energyTop B K.val)+
      (ε:ℂ) • energyTop B (raisedTensor A K).val := by
  have e := top_parts B (complexRaise A K.val)
  rw [complex_raise_re,complex_raise_im] at e
  funext x
  apply Complex.ext <;>
    simp only [equilibriumAction,(top_parts B K.val).1,(top_parts B K.val).2,
      energy_generator_slots ν g ε B A inv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.add_re,Complex.add_im]
  · rw [←congrFun e.1 x]; simp [raisedTensor]
  · rw [←congrFun e.2 x]; simp [raisedTensor]

theorem harmonic_top_parts (B : Matrix I I ℝ) (K : ComplexSlots J k) (ν g : ℝ) :
    GradeParts k (equilibriumAction ν g 0 (energyTop B K)) := by
  have h := top_degree_parts B K
  simpa [GradeParts,Function.comp_def,equilibriumAction] using
    And.intro (physical_harmonic_generator_degree ν g 0 h.1)
      (physical_harmonic_generator_degree ν g 0 h.2)

end
end SlabHeat3D
