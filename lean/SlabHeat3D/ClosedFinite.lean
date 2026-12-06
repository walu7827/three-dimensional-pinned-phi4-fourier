import SlabHeat3D.ClosedCharacter
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

theorem closed_finite {a b c d : Fn} (p : Continuous a) (q : Continuous b) (r : Continuous c)
    {ι : Type} [Fintype ι] (T : ι → RowTerm) (e : ∀ x,d x=∑ i,rowSymbol (T i) x) (X : ℝ) :
    localFour a b c d X=∫ k,closedProduct a b c d X k ∂freeLaw := by
  let w := fun h => localCoefficient a X h*localCoefficient b X h*localCoefficient c X h
  have z (i) : Integrable (closedProduct a b c (rowSymbol (T i)) X) freeLaw :=
    (closed_product_cont p q r (by unfold rowSymbol rowValue stepWave; fun_prop) X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have t (k) : closedProduct a b c d X k=∑ i,closedProduct a b c (rowSymbol (T i)) X k := by
    simp only [closedProduct,e,mul_sum]
  simp_rw [t]
  rw [integral_finset_sum _ (fun i _ => z i)]
  simp_rw [closed_character_integral]
  have s := hasSum_sum (s:=univ) (fun i _ =>
    hasSum_ite_eq (T i).step (w (T i).step*rowValue (T i) X))
  apply HasSum.tsum_eq
  apply s.congr_fun
  intro h
  rw [funext e,local_finite_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases u : (T i).step=h
  · simp [u,w]
  · simp [u,Ne.symm u]

end
end SlabHeat3D
