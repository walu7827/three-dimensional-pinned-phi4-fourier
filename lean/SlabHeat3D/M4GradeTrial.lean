import SlabHeat3D.M4ResSplit
import SlabHeat3D.M4GradeTotal
import SlabHeat3D.M4TrialGrades

/-!
# M4: one middle grade of the read trial

Read-back item 2 on one slab: the grade of level `i<m'` collects `A_i+G_i+L_{i+1}` (`lvA`, `lvG`,
`lvL`). `grade_trial` is `grade_full` with `Z=Z_i`, `Z_h=Z_{i+1}`, `𝒫=` `grP`, `Z_P=Z_{i,P}`, followed by
`grade_total`: the grade is at most the errors of `grade_full` plus `|b_0j!|(B_1+B_2)+B_S+B_G`, where
`B_1,B_2,B_S,B_G` bound the localisation, the last insertion, the selected drift and the Gram
two-leg term.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

theorem cSum_zTTr_sym (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ) (X : Matrix J J ℝ) :
    SlotSymmetric (cSum (j:=2*i+4) X (zTTr hε hs b0 Hh sc a τ z χ C P i r)).ofLp :=
  sym_of_fixed fun p => by
    rw [← ContinuousLinearMap.mul_apply,(permL_cSum _ p).eq,ContinuousLinearMap.mul_apply,
      zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]

set_option maxHeartbeats 8000000 in
/-- **One middle grade of the read trial.** -/
theorem grade_trial (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (hb0 : b0=n*ε^2) (rg : ℕ → ℝ) (hεr : 0 ≤ ε*rg (i+1))
    (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ i+2 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (h : ∀ k,SlotArray J (2*k+2)) (hh : SlotSymmetric (h (i+1))) (Dmm : Matrix J J ℝ) {eD : ℝ}
    (hdesc : ‖((n:ℝ)*ε) • descL (U)⁻¹ (2*(i+1)+1) (zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r)+
      b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
        (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤ eD)
    {B1 B2 BS BG : ℝ}
    (h1 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r)-
      cSum (j:=2*i+4) (Bloc (U) T) (zTTr hε hs b0 Hh sc a τ z χ C P i r))| ≤ B1)
    (h2 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4)
      (recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r))| ≤ B2)
    (hS : |3*(n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) ⟨selectedDrift (U) (U)⁻¹
      (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val,
      fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).2 p t⟩).val t).re)| ≤ BS)
    (hG : |3*ε*(((n:ℝ)*ε)*(((2*(i+2)+2).factorial:ℝ)*∑ t,slotRaise (U)⁻¹ (h (i+1)) t*
      ((allPairs (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val) t).re))| ≤ BG) :
    |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+
        lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)| ≤
      (((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*
          cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(Dmm*(D)ᵀ)))).val))))+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(1+ε*rg (i+1))*
          ‖cSum (j:=2*i+4) (-(Dmm*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖))+
      (|(n:ℝ)*ε| *(((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ (h (i+1)) t^2)*
          (ε^2*rg (i+2)*cLength (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val)))+
        ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*eD)+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(ε*rg (i+1)*
          ‖(∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
            (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖)))+
      |b0*((2*(i+1)+2).factorial:ℝ)| *(B1+B2)+BS+BG := by
  have hf := grade_full (d:=2*(i+1)+1) (U) hT hεr hb0 (hD (i+1) (by omega)) (hD (i+2) (by omega)) hh Dmm (grP (U) Hh a τ z (2*i+4))
    (zTTr hε hs b0 Hh sc a τ z χ C P i r) (recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r)
    (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) (cZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i)
    (gZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i) (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i _)
    (fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).2 p t)
    (zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r) (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r)) hdesc
  simp only at hf
  have := grade_total b0 ((2*(i+1)+2).factorial:ℝ) hf h1 h2 hS hG
  convert this using 3

end
end SlabHeat3D
