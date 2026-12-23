import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.M4GrLayerFree
import SlabHeat3D.M4GrShiftPer

/-!
# M4: the face-layer bound of le:gr-layer under the coarse input

growing.tex, le:gr-layer, third bound: for `Z` with `‖Z‖+√n‖𝖢_jZ‖≤F`,
`sup_{i,l}‖E_{i,l}Z‖≤n^{-1/32+o(1)}`. `layer_coarse` combines the counting bound
`gr_layer_third` (at a spectral width `δ`) with the free-end comparison
`gr_layer_free_coarse`:
`‖E_{i,l}Z‖²≤4(√(δW)+1/(n+1))F²+(2/δ²)(F/√n+jc_εF+√jFn^{-1/4})²`, `W=√(ν²+12)`.
At `δ=n^{-1/8}` this is `n^{-1/16}` times `F²` and coarse factors.
-/

namespace SlabHeat3D
open Matrix Finset Function Tensor EulerSum

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- **le:gr-layer, third bound, under the coarse input.** -/
theorem layer_coarse (hn : 0<n) {δ : ℝ} (hδ : 0<δ) {j : ℕ} (Z : Ten J j) {F : ℝ}
    (hF : ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F)
    (i : Fin j) (l : Fin (n+1)) :
    ‖legOp (layerP (n:=n) (M:=M) l) i Z‖^2 ≤
      4*(Real.sqrt (δ*Real.sqrt (ν^2+12))+1/((n:ℝ)+1))*F^2+
        2/δ^2*(F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹)^2 := by
  rw [layerP_norm_sq]
  refine (gr_layer_third hν hδ i l Z).trans ?_
  have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hz : ‖Z‖ ≤ F := by
    nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z),
      Real.sqrt_nonneg (n:ℝ)]
  have hF0 : 0 ≤ F := (norm_nonneg Z).trans hz
  have hfree := gr_layer_free_coarse hν hε hs hn Z hF
  have hW : 0 ≤ δ*Real.sqrt (ν^2+12) := by positivity
  have h1 : 2*((⌊((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))⌋₊+1:ℕ):ℝ)*(2/((n:ℝ)+1)) ≤
      4*(Real.sqrt (δ*Real.sqrt (ν^2+12))+1/((n:ℝ)+1)) := by
    have hfl : ((⌊((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))⌋₊:ℕ):ℝ) ≤ ((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12)) :=
      Nat.floor_le (by positivity)
    push_cast
    rw [show 4*(Real.sqrt (δ*Real.sqrt (ν^2+12))+1/((n:ℝ)+1))=
      2*(((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))+1)*(2/((n:ℝ)+1)) by field_simp; ring]
    gcongr
  have h2 : ‖cSum (freeDrift (freeRoot n M hν))ᵀ Z‖^2 ≤
      (F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfree 2
  have hZ2 : ‖Z‖^2 ≤ F^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hd : 0 ≤ 2/δ^2 := by positivity
  have h0 : 0 ≤ 2*((⌊((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))⌋₊+1:ℕ):ℝ)*(2/((n:ℝ)+1)) := by positivity
  calc _ ≤ 2*((⌊((n:ℝ)+1)*Real.sqrt (δ*Real.sqrt (ν^2+12))⌋₊+1:ℕ):ℝ)*(2/((n:ℝ)+1))*F^2+
        2/δ^2*(F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ2 h0) (mul_le_mul_of_nonneg_left h2 hd)
    _ ≤ _ := by gcongr

/-- The layer bound of `layer_coarse`. -/
noncomputable def layerB (ν ε : ℝ) (n : ℕ) (δ : ℝ) (j : ℕ) (F : ℝ) : ℝ :=
  Real.sqrt (4*(Real.sqrt (δ*Real.sqrt (ν^2+12))+1/((n:ℝ)+1))*F^2+
    2/δ^2*(F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹)^2)

theorem layer_coarse' (hn : 0<n) {δ : ℝ} (hδ : 0<δ) {j : ℕ} (Z : Ten J j) {F : ℝ}
    (hF : ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F)
    (i : Fin j) (l : Fin (n+1)) : ‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ layerB ν ε n δ j F :=
  Real.le_sqrt_of_sq_le (layer_coarse hν hε hs hn hδ Z hF i l)

/-- **le:gr-loc, first line, on a tensor with the coarse input**: `‖𝒫_jZ‖≤jB_d‖Z‖+`(the cost of
`gr_shift_second` with the layer bound of `layer_coarse`). -/
theorem ins_coarse {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {T : ℝ},0 ≤ T → ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τ i| ≤ H) →
      ∀ (R j : ℕ) {δ : ℝ},0<δ → ∀ (Z : Tensor.Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖Tensor.cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z‖ ≤
        j*Bd*‖Z‖+(j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*‖Z‖+
          2*(2*R+2)*layerB ν ε n δ j F))+
          (j*(Bd+T^(-2:ℝ))*H*‖Tensor.cSum (perGen ν n M) Z‖+j*T^(-2:ℝ)*‖Z‖)) := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,h⟩ := gr_shift_second hν
  refine ⟨κ,τ₀,Q,hκ,hτ₀,hQ,fun n M _ ε hε hs hn T hT ι _ a τ z happ hr1 hr2 Bd hBd H hH hτ R j δ hδ Z F hF => ?_⟩
  have h1 := h n M hε hs hT a τ z happ hr1 hr2 hBd hH hτ R j Z (m:=layerB ν ε n δ j F)
    (fun k l => layer_coarse' hν hε hs hn hδ Z hF k l)
  have h2 := DT_norm (n:=n) (M:=M) hν hBd Z (T:=T)
  calc _ ≤ ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-
          Tensor.cSum (DT (n:=n) (M:=M) ν T) Z‖+‖Tensor.cSum (DT (n:=n) (M:=M) ν T) Z‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

end SlabHeat3D
