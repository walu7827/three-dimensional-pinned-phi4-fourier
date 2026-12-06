import SlabHeat3D.FejerMean
import SlabHeat3D.FejerModes
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

def fejerEntry (f : PacketPoint → ℂ) {n : ℕ} (r : FejerIndex n) :=
  ∫ t,fejerCoefficient r t*f (framePoint t) ∂frameLaw

theorem frame_mean_expand {f : PacketPoint → ℂ} {C : ℝ} (hf : ∀ y,‖f y‖≤C)
    (mf : AEStronglyMeasurable (fun t => f (framePoint t)) frameLaw)
    (n : ℕ) (x : PacketPoint) :
    frameMean f n x=∑ r : FejerIndex n,fejerEntry f r*fejerCharacter r x := by
  have i (r : FejerIndex n) :
      Integrable (fun t => fejerCoefficient r t*f (framePoint t)) frameLaw := by
    simp_rw [mul_comm (fejerCoefficient r _)]
    exact (fejer_coefficient_integrable r).bdd_mul mf (ae_of_all _ fun t => hf _)
  simp only [frameMean,frame_kernel_expand,sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun r _ => (i r).const_mul _)]
  exact sum_congr rfl fun r _ => by rw [integral_const_mul,mul_comm]; rfl

def fejerPolynomial (F : Bool → Bool → PacketPoint → ℂ) (n : ℕ)
    (u : FejerIndex n × Bool × Bool) :=
  fejerMode u.1 (fejerEntry (F u.2.1 u.2.2) u.1) u.2.1 u.2.2

theorem fejer_polynomial_value (F : Bool → Bool → PacketPoint → ℂ)
    (n : ℕ) (x : PacketPoint) (i j : Bool) {C : ℝ} (hf : ∀ y,‖F i j y‖≤C)
    (mf : AEStronglyMeasurable (fun t => F i j (framePoint t)) frameLaw) :
    slabSymbol (fejerPolynomial F n) x i j=frameMean (F i j) n x := by
  rw [frame_mean_expand hf mf]
  unfold slabSymbol
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp [Fintype.sum_prod_type,fejerPolynomial,modeSymbol,fejerMode,modeValue,modePhase,
    fejerCharacter,mul_assoc]

end
end SlabHeat3D
