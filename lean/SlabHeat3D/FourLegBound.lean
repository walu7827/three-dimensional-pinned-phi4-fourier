import SlabHeat3D.FourLegSymmetry
import SlabHeat3D.CrossOperator

/-! # Every cross pair is bounded by two Fourier suprema

Paper (proof of Proposition pr:gap): "For each cross term at fixed time …
Up to bounded multipliers and reflections its operator norm is bounded by
the product of two Fourier suprema."

For any two distinct tested legs `i,j`, `|∫∏G_l(k_l)| ≤ S² ‖G_i‖‖G_j‖`
when the two integrated legs have Fourier coefficients bounded by `S`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped ComplexConjugate

/-- The `L²` norm of a continuous function. -/
def l2n {f : SlabWave → ℂ} (hf : Continuous f) : ℝ := ‖(memLp_wave hf).toLp f‖

theorem waveHat_neg {φ : SlabWave → ℂ} (n : RelativeStep) :
    waveHat (fun y => φ (-y)) n=waveHat φ (-n) := by
  unfold waveHat
  rw [← integral_neg_eq_self (μ:=waveLaw)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [neg_neg,stepWave_arg_neg,stepWave_neg]

theorem l2n_neg {f : SlabWave → ℂ} (hf : Continuous f) :
    l2n (hf.comp continuous_neg)=l2n hf := by
  unfold l2n
  rw [Lp.norm_toLp,Lp.norm_toLp]
  congr 1
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (Measure.measurePreserving_neg waveLaw)

/-- The basic shape: tested legs in slots 0,1. -/
theorem fourLeg_01_le {G₀ G₁ G₂ G₃ : SlabWave → ℂ} (h₀ : Continuous G₀) (h₁ : Continuous G₁)
    (h₂ : Continuous G₂) (h₃ : Continuous G₃) {S : ℝ} (b₂ : ∀ n,‖waveHat G₂ n‖ ≤ S)
    (b₃ : ∀ n,‖waveHat G₃ n‖ ≤ S) : ‖fourLeg G₀ G₁ G₂ G₃‖ ≤ S*S*(l2n h₀*l2n h₁) :=
  cross_conv_le h₀ h₁ h₂ h₃ b₂ b₃

theorem negb {φ : SlabWave → ℂ} {S : ℝ} (b : ∀ n,‖waveHat φ n‖ ≤ S) :
    ∀ n,‖waveHat (fun y => φ (-y)) n‖ ≤ S := fun n => by rw [waveHat_neg]; exact b _

section Pairs
variable {G : Fin 4 → SlabWave → ℂ} (hc : ∀ l,Continuous (G l)) {S : ℝ}
include hc

local notation "F" => fourLeg (G 0) (G 1) (G 2) (G 3)

theorem pair01 (b2 : ∀ n,‖waveHat (G 2) n‖ ≤ S) (b3 : ∀ n,‖waveHat (G 3) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 0)*l2n (hc 1)) := fourLeg_01_le (hc 0) (hc 1) (hc 2) (hc 3) b2 b3

theorem pair02 (b1 : ∀ n,‖waveHat (G 1) n‖ ≤ S) (b3 : ∀ n,‖waveHat (G 3) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 0)*l2n (hc 2)) := by
  rw [fourLeg_refl (hc 0) (hc 1) (hc 2) (hc 3),← l2n_neg (hc 2)]
  exact fourLeg_01_le (hc 0) ((hc 2).comp continuous_neg) ((hc 1).comp continuous_neg) (hc 3) (negb b1) b3

theorem pair03 (b1 : ∀ n,‖waveHat (G 1) n‖ ≤ S) (b2 : ∀ n,‖waveHat (G 2) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 0)*l2n (hc 3)) := by
  rw [fourLeg_swap23 (hc 0) (hc 1) (hc 2) (hc 3),fourLeg_refl (hc 0) (hc 1) (hc 3) (hc 2),
    ← l2n_neg (hc 3)]
  exact fourLeg_01_le (hc 0) ((hc 3).comp continuous_neg) ((hc 1).comp continuous_neg) (hc 2) (negb b1) b2

theorem pair12 (b0 : ∀ n,‖waveHat (G 0) n‖ ≤ S) (b3 : ∀ n,‖waveHat (G 3) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 1)*l2n (hc 2)) := by
  rw [fourLeg_swap01 (hc 0) (hc 1) (hc 2) (hc 3),fourLeg_refl (hc 1) (hc 0) (hc 2) (hc 3),
    ← l2n_neg (hc 2)]
  exact fourLeg_01_le (hc 1) ((hc 2).comp continuous_neg) ((hc 0).comp continuous_neg) (hc 3) (negb b0) b3

theorem pair13 (b0 : ∀ n,‖waveHat (G 0) n‖ ≤ S) (b2 : ∀ n,‖waveHat (G 2) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 1)*l2n (hc 3)) := by
  rw [fourLeg_swap01 (hc 0) (hc 1) (hc 2) (hc 3),fourLeg_swap23 (hc 1) (hc 0) (hc 2) (hc 3),
    fourLeg_refl (hc 1) (hc 0) (hc 3) (hc 2),← l2n_neg (hc 3)]
  exact fourLeg_01_le (hc 1) ((hc 3).comp continuous_neg) ((hc 0).comp continuous_neg) (hc 2) (negb b0) b2

theorem pair23 (b0 : ∀ n,‖waveHat (G 0) n‖ ≤ S) (b1 : ∀ n,‖waveHat (G 1) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc 2)*l2n (hc 3)) := by
  have n0 : Continuous (fun y => G 0 (-y)) := (hc 0).comp continuous_neg
  have n1 : Continuous (fun y => G 1 (-y)) := (hc 1).comp continuous_neg
  have n2 : Continuous (fun y => G 2 (-y)) := (hc 2).comp continuous_neg
  have n3 : Continuous (fun y => G 3 (-y)) := (hc 3).comp continuous_neg
  rw [fourLeg_refl (hc 0) (hc 1) (hc 2) (hc 3),fourLeg_swap01 (hc 0) n2 n1 (hc 3),
    fourLeg_swap23 n2 (hc 0) n1 (hc 3),fourLeg_refl n2 (hc 0) (hc 3) n1,← l2n_neg (hc 2),← l2n_neg (hc 3)]
  exact fourLeg_01_le n2 n3 n0 n1 (negb b0) (negb b1)

/-- **Any cross pair.** -/
theorem pair_any {i j : Fin 4} (hij : i ≠ j)
    (hb : ∀ l,l ≠ i → l ≠ j → ∀ n,‖waveHat (G l) n‖ ≤ S) :
    ‖F‖ ≤ S*S*(l2n (hc i)*l2n (hc j)) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact pair01 hc (hb 2 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · exact pair02 hc (hb 1 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · exact pair03 hc (hb 1 (by decide) (by decide)) (hb 2 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair01 hc (hb 2 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · exact pair12 hc (hb 0 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · exact pair13 hc (hb 0 (by decide) (by decide)) (hb 2 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair02 hc (hb 1 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair12 hc (hb 0 (by decide) (by decide)) (hb 3 (by decide) (by decide))
  · exact pair23 hc (hb 0 (by decide) (by decide)) (hb 1 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair03 hc (hb 1 (by decide) (by decide)) (hb 2 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair13 hc (hb 0 (by decide) (by decide)) (hb 2 (by decide) (by decide))
  · rw [mul_comm (l2n _)]; exact pair23 hc (hb 0 (by decide) (by decide)) (hb 1 (by decide) (by decide))

end Pairs

end
end SlabHeat3D
