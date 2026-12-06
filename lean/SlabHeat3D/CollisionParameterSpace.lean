import SlabHeat3D.WeakCollisionRank
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


abbrev MorseParameter := Fin 6 → ℝ
abbrev MorseVariable := Fin 3 → ℝ
abbrev MorsePoint := MorseParameter × MorseVariable

def morseAxis (i : Fin 3) : MorseVariable := Pi.single i 1

theorem morse_axis_sum (y : MorseVariable) : ∑ i,y i • morseAxis i=y := by
  funext j
  simp [Finset.sum_apply,morseAxis,Pi.single_apply]

def morseSpan (v : Fin 3 → WaveOffsets) : MorseVariable →ₗ[ℝ] WaveOffsets where
  toFun y := ∑ i,y i • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum,smul_smul]

theorem morse_span_axis (v : Fin 3 → WaveOffsets) (i : Fin 3) :
    morseSpan v (morseAxis i)=v i := by
  simp [morseSpan,morseAxis,Pi.single_apply,ite_smul]

/-- Keep all six parameters by taking a linear complement to the selected
three directions. No nondegeneracy is needed on the complement. -/
theorem complete_morse_coordinates (A : MorseVariable →ₗ[ℝ] WaveOffsets)
    (h : Function.Injective A) :
    ∃ E : MorsePoint ≃L[ℝ] WaveOffsets,∀ y,E (0,y)=A y := by
  obtain ⟨S,s⟩ := A.range.exists_isCompl
  let B := (S.prodEquivOfIsCompl A.range s.symm)
  let C := LinearEquiv.ofInjective A h
  have dim : Module.finrank ℝ MorseParameter=Module.finrank ℝ S := by
    have u := B.finrank_eq
    rw [Module.finrank_prod,←C.finrank_eq] at u
    simp only [MorseParameter,MorseVariable,WaveOffsets,RealTriple,Module.finrank_prod,
      Module.finrank_pi,Module.finrank_self,Fintype.card_fin] at u ⊢
    omega
  obtain ⟨D⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  refine ⟨((D.prodCongr C).trans B).toContinuousLinearEquiv,fun y => ?_⟩
  change (D 0 : WaveOffsets)+(C y : WaveOffsets)=A y
  rw [map_zero]
  exact zero_add _

end
end SlabHeat3D
