import SlabHeat3D.M4QMulti
import SlabHeat3D.Same220Diagonal

/-!
# M4: the second-order diagonal estimate with explicit errors (R22 `diagonal_same220` at one slab)

graded.tex le:second-order, first identity: on separated inputs
`(L_{jj}-C_j)V = εP_jV + ε²M_jV + o(ε²)`. The Lean realization `diagonal_same220` (fixed degree)
assembles `close_diagonal194` from `weak194` + `small_cross194` (cross Gram blocks to lower degree),
`return_bound194` + `shift_error194` (the single two-point correction `ε²D_*`) and
`diag.near` (inverse Gram on the selected drift), with every input made small by eventual
statements. Here the same assembly is done at one slab and any degree `k+3`, with the inputs as
explicit numbers (`diag_combine`): each is supplied by the quantitative lemmas
`projection_q`, `slice_projection_q`, `slices_q`, `multi_q`, `selected_q`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "F" => driftCost ν 1

include p a s in
/-- **The second-order diagonal estimate with explicit inputs.** -/
theorem diag_combine {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (x : symmetricTensors J (k+3)) {b c σ μ κ ζ : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c) (σp : 0 ≤ σ)
    (proj : projection194 p a s x.val (ε*b))
    (slice : (∑ i,∫ z,‖lowSlice194 p a s x.val i z‖^2 ∂γ)/slabVolume n M ≤ 8*(ε*c)^2)
    (stk : stack194 (fun i => layerSize (multi194 p a s (k+2) true (headSlices x.val i))) ≤ ε^2*σ)
    (mlt : ∀ h,layerSize (multi194 p a s (k+3) true (driftLeg U h x.val)) ≤ ε^2*μ)
    (corr : ∀ y : symmetricTensors J (k+3),y.val=harmonicAction U x.val →
      layerSize ((E y).val-act194 (normalizedGram U γ) y.val) ≤ ε^2*κ)
    (sel : layerSize (selectedDrift U U⁻¹ x.val) ≤ ζ) :
    layerSize ((q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
      2*(ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ)+
        (((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val))+
          ((k+3:ℕ):ℝ)*(ε^2*μ)+ε^2*κ+3*ε*(ε*ρ*ζ)+
          ε^2*(ε*ρ*(((k+2+1:ℕ):ℝ)*forceGapCost ν*F*layerSize x.val)))) := by
  have Fp : 0 ≤ F := zero_le_one.trans (drift_cost_one zero_le_one)
  let y : symmetricTensors J (k+3) := ⟨harmonicAction U x.val,harmonic_action_symmetric U x.property⟩
  let z : symmetricTensors J (k+3) := ⟨selectedDrift U U⁻¹ x.val,selected_drift_symmetric U U⁻¹ x.property⟩
  have w : ∀ H : symmetricTensors J (k+3),
      ‖∑ i,conj (H.val i)*((E (q x)).val-front194 p a s x.val) i‖/slabVolume n M ≤
        (ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ))*layerSize H.val := by
    intro H
    have h := small_cross194 (L:=k+1) p a s sm H.property x.property bp cp proj slice
    refine (weak194 p a s diag H x).trans ((add_le_add h (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left stk (by positivity)) (layer_size_nonneg _))).trans (le_of_eq ?_))
    push_cast; ring
  have wp : 0 ≤ ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ) := by
    have := cross_cost_pos194 ν (k+1)
    positivity
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have shift : layerSize ((∑ h,slicedPair194 U γ h x.val)-pairAction194 U γ (harmonicAction U x.val)-
      (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
        ((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val)) := by
    have t := div_le_div_of_nonneg_right (shift_error194 (k:=k+2) p a s sm2 x.property) vp
    refine t.trans (le_of_eq ?_)
    unfold layerSize; ring
  have mass : layerSize ((∑ h,slicedPair194 U γ h x.val)+((-3:ℂ)*ε) • allPairs U⁻¹ y.val-
      (E y).val-(ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
        ((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val))+
          ((k+3:ℕ):ℝ)*(ε^2*μ)+ε^2*κ := by
    refine (return_bound194 (L:=k+2) p a s x.val x.property (E y).val).trans ?_
    refine add_le_add (add_le_add shift ?_) (corr y rfl)
    refine (sum_le_sum fun h _ => mlt h).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have prod : layerSize ((3*(ε:ℂ)) • ((E z).val-z.val)) ≤ 3*ε*(ε*ρ*ζ) := by
    rw [smul_layer_size,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    have nr := div_le_div_of_nonneg_right (diag.near z) vp
    rw [mul_div_assoc] at nr
    exact mul_le_mul_of_nonneg_left (nr.trans (mul_le_mul_of_nonneg_left sel (by positivity)))
      (by positivity)
  refine (close_diagonal194 p a s diag ρp x y z rfl rfl wp w).trans ?_
  gcongr


end
end SlabHeat3D.EulerSum
