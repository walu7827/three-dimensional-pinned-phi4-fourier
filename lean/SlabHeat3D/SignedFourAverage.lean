import SlabHeat3D.FourPolarProduct
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

private theorem collect_slots (w : FourSigns → ℂ) (a b : FourSigns → Fin 4 → ℂ) :
    (∑ i,∑ j,∑ s,w s*(-Complex.I*a s i)*(-Complex.I*b s j))=
    ∑ s,-(w s*(∑ i,a s i)*(∑ j,b s j)) := by
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [mul_sum,sum_mul,←sum_neg_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  calc
    _ = Complex.I^2*(w s*a s i*b s j) := by ring
    _ = _ := by rw [Complex.I_sq,neg_one_mul]

/-- R6 (53). Both factors -i survive the slot average. Combining
their product with 4!/4² and the four factors 1/2 gives -3/32. -/
theorem signed_four_average {ν : ℝ} (p : 0<ν) (u ℓ l q X : ℝ) (k : FreeWaves) :
    (24/4^2:ℂ)*(∑ i,∑ j,pairedProduct (recordLine ν u ℓ l q) X i j k)=
    (-3/32:ℂ)*∑ s,fourPhaseTerm ν u ℓ l q X s k := by
  simp_rw [paired_polar p]
  rw [collect_slots (fun s => ∏ t,lineWeight ν u (X,closedWaves k t) (s t))
    (fun s i => signedLeg ν ℓ l q (X,closedWaves k i) (s i) false)
    (fun s i => signedLeg ν ℓ l q (X,closedWaves k i) (s i) true),mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [line_weight_product,fourPhaseTerm,fourAmplitude,slotSum,slotSum]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end SlabHeat3D
