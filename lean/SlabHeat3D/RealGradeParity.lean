import SlabHeat3D.GradeParts
import SlabHeat3D.GibbsDegreeParity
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


theorem pad_same_parity {p : Ph → ℝ} (hp : Pol l p) (hle : l≤k) (same : l%2=k%2) :
    Pol k p := by
  obtain ⟨r,e⟩ : ∃ r,k=l+2*r := ⟨(k-l)/2,by omega⟩
  rw [e]
  clear e hle same
  induction r with
  | zero => simpa using hp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc]; exact ih.pad

theorem opposite_grade_zero {a f : Ph → ℝ} (ha : Pol l a) (hf : Pol k f)
    (opp : l%2≠k%2) (ν g ε : ℝ) : (∫ x,a x*f x ∂gibbs n M ν g ε)=0 := by
  by_cases even : l%2=0
  · exact physical_gibbs_even_odd_orthogonal ν g ε (j:=l/2) (k:=k/2) (f:=a) (a:=f)
      (by rw [show 2*(l/2)=l by omega]; exact ha)
      (by rw [show 2*(k/2)+1=k by omega]; exact hf)
  · simp_rw [mul_comm (a _) (f _)]
    exact physical_gibbs_even_odd_orthogonal ν g ε (j:=k/2) (k:=l/2) (f:=f) (a:=a)
      (by rw [show 2*(k/2)=k by omega]; exact hf)
      (by rw [show 2*(l/2)+1=l by omega]; exact ha)

include hν hg he in
theorem real_grade_all_parities (B : Matrix I I ℝ) (K : SlotArray J (k+2)) :
    ∃ f : Ph → ℝ, Pol (k+2) f ∧ Pol k (fun x => f x-energySlots B K x) ∧
      ∀ d<k+2,∀ p,Pol d p → (∫ x,p x*f x ∂γ)=0 := by
  obtain ⟨b,hb,e⟩ := slot_lower_correction hν hg he B K
  let f := fun x => energySlots B K x-b x
  have hf : Pol (k+2) f := (energy_slots_degree B K).sub hb.pad
  have m : realTrial hν hg he hf.temperate ∈ gibbsNextGrade (n:=n) (M:=M) hν hg he k :=
    e.symm ▸ (slotObservable hν hg he B K).property
  refine ⟨f,hf,?_,?_⟩
  · simpa [f] using hb.scale (-1)
  intro d hd p hp
  by_cases same : d%2=k%2
  · exact (real_trial_orthogonal hν hg he hf.temperate).mp m.2 p
      (pad_same_parity hp (by omega) same)
  · exact opposite_grade_zero hp hf (by omega) ν g ε

include hν hg he in
theorem parts_test_all {f : Ph → ℂ} (hf : GradeParts (k+1) f)
    (r : ∀ d<k+1,∀ p,Pol d p → (∫ x,p x*(f x).re ∂γ)=0)
    (i : ∀ d<k+1,∀ p,Pol d p → (∫ x,p x*(f x).im ∂γ)=0) :
    phasePolys n M k ≤ orthogonalTests γ f := by
  apply Submodule.span_le.mpr
  rintro a ⟨d,hd,p,hp,rfl⟩
  have t := tempered_pair_integrable hν hg he
    (Complex.ofRealCLM.hasTemperateGrowth.comp hp.temperate) (phase_polys_growth (parts_phase hf))
  change Integrable (fun x => conj (p x:ℂ)*f x) γ at t
  refine ⟨t,Complex.ext ?_ ?_⟩
  · refine (integral_re t).symm.trans ?_
    change (∫ x,(conj (p x:ℂ)*f x).re ∂γ)=_
    simpa using r d (by omega) p hp
  · refine (integral_im t).symm.trans ?_
    change (∫ x,(conj (p x:ℂ)*f x).im ∂γ)=_
    simpa using i d (by omega) p hp

end
end SlabHeat3D
