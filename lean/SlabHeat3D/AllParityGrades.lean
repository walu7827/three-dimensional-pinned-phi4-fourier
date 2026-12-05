import SlabHeat3D.RealGradeParity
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

/-- The finite real projections realize the very same complex O in
R20. This also gives O at the upper output degree without asking for
a smallness bound two degrees beyond the input. -/
theorem parity_grade_exists (B : Matrix I I ℝ) (K : ComplexSlots J (k+2)) :
    ∃ f, IsGibbsGrade B γ K f ∧ GradeParts k (f-energyTop B K) := by
  obtain ⟨a,pa,ra,oa⟩ := real_grade_all_parities hν hg he B (Complex.re ∘ K)
  obtain ⟨b,pb,rb,ob⟩ := real_grade_all_parities hν hg he B (Complex.im ∘ K)
  let f := fun x => (a x:ℂ)+(b x:ℂ)*Complex.I
  have r : Complex.re ∘ f=a := by funext x; simp [f]
  have i : Complex.im ∘ f=b := by funext x; simp [f]
  have p : GradeParts (k+2) f := by rw [GradeParts,r,i]; exact ⟨pa,pb⟩
  have low : GradeParts k (f-energyTop B K) := by
    rw [←(top_parts B K).1] at ra
    rw [←(top_parts B K).2] at rb
    simpa [GradeParts,Function.comp_def,f] using And.intro ra rb
  refine ⟨f,⟨phase_polys_mono (Nat.le_succ _) (parts_phase low),
    parts_test_all hν hg he p ?_ ?_⟩,low⟩
  · intro d hd p hp; simpa [f] using oa d hd p hp
  · intro d hd p hp; simpa [f] using ob d hd p hp

theorem linear_top_grade (B : Matrix I I ℝ) (K : ComplexSlots J 1) :
    IsGibbsGrade B γ K (energyTop B K) := by
  have h := top_degree_parts B K
  refine ⟨by rw [sub_self]; exact Submodule.zero_mem _,parts_test_all hν hg he h ?_ ?_⟩
  · intro d hd p hp
    exact opposite_grade_zero hp h.1 (by omega) ν g ε
  · intro d hd p hp
    exact opposite_grade_zero hp h.2 (by omega) ν g ε

theorem grade_lower_parts {K : ComplexSlots J (k+2)} {f : Ph → ℂ}
    (hf : IsGibbsGrade B γ K f) : GradeParts k (f-energyTop B K) := by
  obtain ⟨b,hb,p⟩ := parity_grade_exists hν hg he B K
  rw [gibbs_grade_unique hν hg he hf hb]
  exact p

theorem grade_parts {K : ComplexSlots J (k+1)} {f : Ph → ℂ}
    (hf : IsGibbsGrade B γ K f) : GradeParts (k+1) f := by
  cases k with
  | zero =>
    rw [gibbs_grade_unique hν hg he hf (linear_top_grade hν hg he B K)]
    exact top_degree_parts B K
  | succ k =>
    have h := parts_add (parts_pad (grade_lower_parts hν hg he hf)) (top_degree_parts B K)
    rwa [sub_add_cancel] at h

theorem grade_global_sign {K : ComplexSlots J (k+1)} {f : Ph → ℂ}
    (hf : IsGibbsGrade B γ K f) (x : Ph) : f (-x)=(-1:ℂ)^(k+1)*f x := by
  have p := grade_parts hν hg he hf
  rw [show (-1:ℂ)^(k+1)=(((-1:ℝ)^(k+1):ℝ):ℂ) by simp]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; exact p.1.parity x
  · rw [Complex.im_ofReal_mul]; exact p.2.parity x

end
end SlabHeat3D
