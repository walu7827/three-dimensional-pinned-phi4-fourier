import SlabHeat3D.GradeReversal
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


theorem action_growth {f : Ph → ℂ} (hf : TG f) (ν g ε : ℝ) : TG (equilibriumAction ν g ε f) :=
  (Complex.ofRealCLM.hasTemperateGrowth.comp (physical_trial_generator_temperate ν g ε 0
    (Complex.reCLM.hasTemperateGrowth.comp hf))).add
    ((Complex.ofRealCLM.hasTemperateGrowth.comp (physical_trial_generator_temperate ν g ε 0
      (Complex.imCLM.hasTemperateGrowth.comp hf))).mul (Function.HasTemperateGrowth.const _))

include hν hg he

private theorem split_pair {a b : Ph → ℂ} (ha : TG a) (hb : TG b) :
    (∫ x,conj (a x)*b x ∂γ).re =
      (∫ x,(a x).re*(b x).re ∂γ)+(∫ x,(a x).im*(b x).im ∂γ) ∧
    (∫ x,conj (a x)*b x ∂γ).im =
      (∫ x,(a x).re*(b x).im ∂γ)-(∫ x,(a x).im*(b x).re ∂γ) := by
  have i := tempered_pair_integrable hν hg he ha hb
  have t {u v : Ph → ℝ} (hu : TG u) (hv : TG v) :=
    (physical_temperate_integrable hν hg he (hu.mul hv)).1
  have ar : TG (Complex.re ∘ a) := Complex.reCLM.hasTemperateGrowth.comp ha
  have ai : TG (Complex.im ∘ a) := Complex.imCLM.hasTemperateGrowth.comp ha
  have br : TG (Complex.re ∘ b) := Complex.reCLM.hasTemperateGrowth.comp hb
  have bi : TG (Complex.im ∘ b) := Complex.imCLM.hasTemperateGrowth.comp hb
  constructor
  · refine (integral_re i).symm.trans ?_
    simpa [Function.comp_def] using integral_add (t ar br) (t ai bi)
  · refine (integral_im i).symm.trans ?_
    simpa [Function.comp_def,sub_eq_add_neg] using integral_sub (t ar bi) (t ai br)

/-- True complex Gibbs adjoint, with momentum reversal on both sides.
The slab is of positive length as in the finite-time reversal theorem. -/
theorem reversed_action_pair (hn : 0<n) {a f : Ph → ℂ} (ha : TG a) (hf : TG f) :
    (∫ x,conj (a x)*L f x ∂γ)=∫ x,conj (L (a ∘ Θ) x)*f (Θ x) ∂γ := by
  have t := momentum_reverse_temperate (n:=n) (M:=M)
  have p := split_pair hν hg he ha (action_growth hf ν g ε)
  have q := split_pair hν hg he ((action_growth (ha.comp t) ν g ε).comp t) hf
  have ar : TG (Complex.re ∘ a) := Complex.reCLM.hasTemperateGrowth.comp ha
  have ai : TG (Complex.im ∘ a) := Complex.imCLM.hasTemperateGrowth.comp ha
  have fr : TG (Complex.re ∘ f) := Complex.reCLM.hasTemperateGrowth.comp hf
  have fi : TG (Complex.im ∘ f) := Complex.imCLM.hasTemperateGrowth.comp hf
  simp only [Function.comp_apply] at q
  have e : (∫ x,conj (a x)*L f x ∂γ)=∫ x,conj (L (a ∘ Θ) (Θ x))*f x ∂γ := by
    apply Complex.ext
    · rw [p.1,q.1]
      simpa [equilibriumAction,Function.comp_def] using
        congrArg₂ (· + ·) (real_generator_adjoint hν hg he hn ar fr)
          (real_generator_adjoint hν hg he hn ai fi)
    · rw [p.2,q.2]
      simpa [equilibriumAction,Function.comp_def] using
        congrArg₂ (· - ·) (real_generator_adjoint hν hg he hn ar fi)
          (real_generator_adjoint hν hg he hn ai fr)
  rw [e]
  have mp := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  have hi := tempered_pair_integrable hν hg he (action_growth (ha.comp t) ν g ε) (hf.comp t)
  rw [←mp.map_eq] at hi
  have eq := integral_map mp.aemeasurable hi.aestronglyMeasurable
  rw [mp.map_eq] at eq
  simpa only [Function.comp_apply,momentumReverse,neg_neg] using eq.symm

end
end SlabHeat3D
