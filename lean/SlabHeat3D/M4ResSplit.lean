import SlabHeat3D.M4WeakAssemble
import SlabHeat3D.M4LevelSplit

/-!
# M4: the residual of the read-back in its paper terms

`level_split` writes level `i` as `A_i-S_i+G_i+L_i`: the same-degree drift reading `A_i`, the
artificial damping `S_i`, the insertion `G_i` and the descent read one grade lower `L_i`
(`lvA`, `lvS`, `lvG`, `lvL`). With `regroup_read_levels` the residual of `read_integrand_eq` is
`(L_0-χ\,\mathrm{quad})+∑_{i<m'}(A_i+G_i+L_{i+1})+(A_{m'}+G_{m'})-∑_iS_i-\mathrm{rise}_{m'}`
(`residual_eq`): the first row, the grades read by `grade_full`, the top level, the artificial
damping and the last rise — the uncancelled terms listed in technical.tex.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

theorem cZ_sym (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ) : SlotSymmetric (cSum (j:=2*i+4) (D)ᵀ (zTTr hε hs b0 Hh sc a τ z χ C P i r)).ofLp :=
  sym_of_fixed fun p => by
    rw [← ContinuousLinearMap.mul_apply,(permL_cSum _ p).eq,ContinuousLinearMap.mul_apply,
      zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]

theorem gZ_sym (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ) : SlotSymmetric (grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r-
    recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r)).ofLp :=
  sym_of_fixed fun p => by
    rw [← ContinuousLinearMap.mul_apply,(permL_grP _ _ _ _ _ p).eq,ContinuousLinearMap.mul_apply,map_sub,
      zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ,rec_slab_symm _ _ _ _ _ _ _ _ _ hχ _ (src0Tr_fixed hε hs C) i P r p]

/-- The same-degree drift reading of level `i`. -/
def lvA (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  ((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*((∑ t,h (i+1) t*((Eg (i+1) (symC _ (cZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i))).val t).re)-
    ∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))))).val t).re))

/-- The artificial damping of level `i`. -/
def lvS (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  ((2*(i+1)+2).factorial:ℝ)*(sc i*∑ t,h (i+1) t*((Eg (i+1)
    (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val t).re)

/-- The insertion reading of level `i`. -/
def lvG (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  ((2*(i+1)+2).factorial:ℝ)*(b0*∑ t,h (i+1) t*((Eg (i+1) (symC _ (gZ_sym hε hs b0 Hh sc a τ z χ C hχ P r i))).val t).re)

/-- The descent of level `i`, read one grade lower. -/
def lvL (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) : ℝ :=
  (n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise (U)⁻¹ (h i) t*((Eg (i+1)
    (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val t).re)

theorem levelRd_parts (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i=
      lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i-lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+
        lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h i :=
  level_split hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i

/-- **The residual in its paper terms.** -/
theorem residual_eq (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (mm : ℕ) (Q0 : ℝ) :
    (∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-Q0=
    (lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-Q0)+
      ∑ i ∈ range mm,(lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+
        lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1))+
      (lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm)-
      ∑ i ∈ range (mm+1),lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm := by
  simp_rw [levelRd_parts hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h]
  rw [regroup_read_levels]
  ring

/-- **The residual bounded by its paper terms.** -/
theorem residual_abs_le (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (mm : ℕ) (Q0 : ℝ) :
    |(∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-Q0| ≤
    |lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-Q0|+
      ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+
        lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|+
      |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm|+
      ∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i|+
      |riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm| := by
  rw [residual_eq hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h]
  have h1 := Finset.abs_sum_le_sum_abs (fun i => lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
    lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)) (range mm)
  have h2 := Finset.abs_sum_le_sum_abs (fun i => lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i) (range (mm+1))
  set X1 := lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-Q0
  set X2 := ∑ i ∈ range mm,(lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+
        lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1))
  set X3 := lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm
  set X4 := ∑ i ∈ range (mm+1),lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i
  set X5 := riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm
  have t : |X1+X2+X3-X4-X5| ≤ |X1|+|X2|+|X3|+|X4|+|X5| := by
    have := abs_add_three X1 X2 X3
    have := abs_sub (X1+X2+X3) X4
    have := abs_sub (X1+X2+X3-X4) X5
    linarith
  linarith

end
end SlabHeat3D
