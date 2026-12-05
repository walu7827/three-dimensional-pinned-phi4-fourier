import SlabHeat3D.ReversedGenerator
import SlabHeat3D.GibbsRise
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


include hν hg he

/-- In the adjoint test the reversed generator can raise by at most
two. Every lower test strictly below j-2 therefore disappears. -/
theorem action_no_deep_grade (hn : 0<n) {K : symmetricTensors J (k+3)}
    {f : Ph → ℂ} (hf : IsGibbsGrade B γ K.val f) :
    phasePolys n M k ≤ orthogonalTests γ (L f) := by
  apply Submodule.span_le.mpr
  rintro a ⟨d,hd,p,hp,rfl⟩
  let b := fun x => (p x:ℂ)
  have h : GradeParts d b := by
    simpa [GradeParts,b,Function.comp_def] using And.intro hp (ParityPolynomial.zero (E:=Ph) d)
  have t := phase_polys_growth (parts_phase h)
  have r : GradeParts d (b ∘ Θ) :=
    ⟨h.1.comp_linear (momentumReversalLinear n M),h.2.comp_linear (momentumReversalLinear n M)⟩
  have q := phase_polys_mono (show d+2≤k+2 by omega) (parts_phase (parts_action r ν g ε))
  refine ⟨tempered_pair_integrable hν hg he t (action_growth (grade_growth hf) ν g ε),?_⟩
  exact (reversed_action_pair hν hg he hn t (grade_growth hf)).trans ((reverse_grade hf).2 q).2

theorem action_no_constant (hn : 0<n) {f : Ph → ℂ} (hf : TG f) :
    (∫ x,L f x ∂γ)=0 := by
  have e := reversed_action_pair hν hg he hn (Function.HasTemperateGrowth.const (1:ℂ)) hf
  have m (c : ℝ) (s : I) : momentumD s (fun _ : Ph => c)=fun _ => 0 := by
    funext x; simp [momentumD]
  have z (x : Ph) : L ((fun _ : Ph => (1:ℂ)) ∘ Θ) x=0 := by
    simp [equilibriumAction,Function.comp_def,generator_from_slabDrift,m]
  simp only [z,map_one,one_mul,map_zero,zero_mul,integral_zero] at e
  exact e

/-- Before any Gram approximation: pair j+2 against j using
the true adjoint and the exact rise on the reversed lower test. -/
theorem descent_reversed_pair (hn : 0<n) (A : Matrix I I ℝ) (inv : A*B=1)
    {H : symmetricTensors J (k+1)} {K : symmetricTensors J (k+3)} {a f u : Ph → ℂ}
    (ha : IsGibbsGrade B γ H.val a) (hf : IsGibbsGrade B γ K.val f)
    (hu : IsGibbsGrade B γ (raisedTensor A (reverseTensor H)).val u) :
    (∫ x,conj (a x)*L f x ∂γ)=(ε:ℂ)*(∫ x,conj (u x)*f (Θ x) ∂γ) := by
  rw [reversed_action_pair hν hg he hn (grade_growth ha) (grade_growth hf)]
  have low := grade_rise_remainder hν hg he A inv (reverse_grade ha) hu
  have z := ((reverse_grade hf).2 (phase_polys_mono (Nat.le_succ _) (parts_phase low))).2
  have t := grade_growth (reverse_grade hf)
  have i := tempered_pair_integrable hν hg he (action_growth (grade_growth (reverse_grade ha)) ν g ε) t
  have j := (tempered_pair_integrable hν hg he (grade_growth hu) t).const_mul (ε:ℂ)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,Complex.conj_ofReal,
    sub_mul,mul_assoc] at z
  exact sub_eq_zero.mp ((integral_sub i j).symm.trans z) |>.trans (integral_const_mul _ _)

end
end SlabHeat3D
