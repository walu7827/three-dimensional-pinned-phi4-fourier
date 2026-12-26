import SlabHeat3D.M4GradeTrial

/-!
# M4: the top grade of the read trial

Read-back item 3 on one slab: the top level `m` of the trial has no level above it, so its grade is
`A_m+G_m` alone (`lvA`, `lvG`, no descent `L_{m+1}`). `grade_top` is `grade_full` with `Z_h=0`
(so the descent, the `ε^2ρ` term and the Gram term of the next level vanish), followed by
`grade_total`: the grade is at most the diagonal, `D_{mm}`, return and descent errors plus
`|b_0j!|(B_1+B_2)+B_S`, where the descent error now bounds `‖b_0∫_0^T6(KU^*)Z_m‖`.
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

theorem allPairs_zero (A : Matrix I I ℝ) {k : ℕ} : allPairs A (0 : (Fin (k+1) → J) → ℂ)=0 := by
  funext a; simp [allPairs,twoLegAction]

theorem symC_zero {d : ℕ} (h0 : SlotSymmetric (0 : Ten J (d+1)).ofLp) : symC _ h0=0 := by
  apply Subtype.ext; funext t; simp [symC,cSlots]

set_option maxHeartbeats 8000000 in
/-- **The top grade of the read trial.** -/
theorem grade_top (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (hb0 : b0=n*ε^2) (rg : ℕ → ℝ) (hεr : 0 ≤ ε*rg (i+1))
    (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ i+2 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (h : ∀ k,SlotArray J (2*k+2)) (hh : SlotSymmetric (h (i+1))) (Dmm : Matrix J J ℝ) {eD : ℝ}
    (hdesc : ‖b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
        (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤ eD)
    {B1 B2 BS : ℝ}
    (h1 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r)-
      cSum (j:=2*i+4) (Bloc (U) T) (zTTr hε hs b0 Hh sc a τ z χ C P i r))| ≤ B1)
    (h2 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4)
      (recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r))| ≤ B2)
    (hS : |3*(n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) ⟨selectedDrift (U) (U)⁻¹
      (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val,
      fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).2 p t⟩).val t).re)| ≤ BS) :
    |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| ≤
      (((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*
          cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(Dmm*(D)ᵀ)))).val))))+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(1+ε*rg (i+1))*
          ‖cSum (j:=2*i+4) (-(Dmm*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖))+
      (((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*eD)+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(ε*rg (i+1)*
          ‖(∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
            (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖)))+
      |b0*((2*(i+1)+2).factorial:ℝ)| *(B1+B2)+BS := by
  have h0 : SlotSymmetric (0 : Ten J (2*(i+1)+1+2+1)).ofLp := fun p t => rfl
  have hdesc' : ‖((n:ℝ)*ε) • descL (U)⁻¹ (2*(i+1)+1) (0 : Ten J (2*(i+1)+1+2+1))+
      b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
        (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤ eD := by
    rw [map_zero,smul_zero,zero_add]; exact hdesc
  have hf := grade_full (d:=2*(i+1)+1) (U) hT hεr hb0 (hD (i+1) (by omega)) (hD (i+2) (by omega)) hh Dmm (grP (U) Hh a τ z (2*i+4))
    (zTTr hε hs b0 Hh sc a τ z χ C P i r) (recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r)
    (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) (cZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i)
    (gZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i) (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i _)
    (fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).2 p t)
    0 h0 hdesc'
  simp only [symC_zero,map_zero,ZeroMemClass.coe_zero,allPairs_zero,Pi.zero_apply,Complex.zero_re,mul_zero,
    sum_const_zero,add_zero,sub_zero] at hf
  have hc0 : cLength (0 : (Fin (2*(i+1)+1+2+1) → J) → ℂ)=0 := by simp [cLength,cMass]
  simp only [hc0,mul_zero,zero_add,add_zero] at hf
  have := grade_total (G:=0) b0 ((2*(i+1)+2).factorial:ℝ) (by simpa only [sub_zero] using hf) h1 h2 hS (le_of_eq abs_zero)
  rw [add_zero] at this
  convert this using 3

end
end SlabHeat3D
