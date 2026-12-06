import SlabHeat3D.Return44Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Sq" => Matrix J J ℂ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "V₀" => (slabVolume n M:ℂ)

theorem native44_cont (W : Root) (A : Quad) (j : Fin 4) (i : S) (b : J) :
    Continuous (fun t => native44 W A t j i b) := by
  have a : Continuous (fun t => oneCoefficientFlow W t (energyPositionRow W⁻¹ i)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (one_coefficient_flow_derivative W _ t).continuousAt
  have c := coefficient_cont W
  unfold native44
  apply continuous_finset_sum
  intro l _
  apply Continuous.mul _ continuous_const
  fin_cases j
  · exact Complex.continuous_ofReal.comp ((continuous_apply l).comp a)
  · exact Complex.continuous_ofReal.comp ((continuous_apply l).comp a)
  · exact Complex.continuous_ofReal.comp ((continuous_apply l).comp a)
  · change Continuous (fun t => flowedMomentumRow W A t i l)
    exact continuous_finset_sum _ fun d _ =>
      (Complex.continuous_ofReal.comp (c l d)).mul continuous_const

theorem slots44_cont (A : Quad) (T : Sq) (b : Fin 4 → J) :
    Continuous (fun t => slots44 U A t T b) := by
  have a := native44_cont U A
  simp only [slots44,Pi.smul_apply,smul_eq_mul,sum_apply,graph44_tensor hν he hs,
    contraction44,Matrix.vecMul,dotProduct]
  fun_prop

def integrated44 (W : Root) (A : Quad) (T ξ : ℝ) : ComplexSlots J 4 :=
  fun b => ∫ t in Ioc 0 T,portPhase ξ t*slots44 W A t (complexChart W⁻¹) b

theorem output44_average (A : Quad) (T ξ : ℝ) :
    PolynomialAverage 6 (volume.restrict (Ioc 0 T)) (portPhase ξ) (output44 U A)
      (energyAppellTensor U H (integrated44 U A T ξ)) :=
  wick_time_average hν he hs (show 4≤6 by decide)
    (K:=fun t => slots44 U A t (complexChart U⁻¹))
    (fun b => (slots44_cont hν he hs A _ b).integrableOn_Ioc)
    (ae_of_all _ (output44_energy hν he hs A)) ξ

/-- Use the same linear read for the outer clock and its fourth
component. The normalization cancels in the normal equation. -/
theorem pair44_normal (L : ComplexSlots J 4) {f g : Ph → ℂ}
    (a : f ∈ phasePolys n M 6) (b : g ∈ phasePolys n M 6) :
    f-g ∈ orthogonalTests H (energyAppellTensor U H L) ↔
      slabPair H (energyAppellTensor U H L) f=slabPair H (energyAppellTensor U H L) g := by
  have h (u : Ph → ℂ) (hu : u ∈ phasePolys n M 6) :
      Integrable (fun x => conj (energyAppellTensor U H L x)*u x) H :=
    fourth_complex_integrable hν he hs
      ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
        (energy_tensor_growth U H L)).mul (phase_polys_growth hu))
  have v : V₀≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have eq : (∫ x,conj (energyAppellTensor U H L x)*(f-g) x ∂H)=
      (∫ x,conj (energyAppellTensor U H L x)*f x ∂H)-
      ∫ x,conj (energyAppellTensor U H L x)*g x ∂H := by
    simp only [Pi.sub_apply,mul_sub,integral_sub (h f a) (h g b)]
  unfold slabPair
  rw [div_left_inj' v,←sub_eq_zero,←eq]
  exact ⟨fun o => (return_ortho_swap o).2,fun e =>
    return_ortho_swap ⟨h _ (Submodule.sub_mem _ a b),e⟩⟩

end
end SlabHeat3D.EulerSum
