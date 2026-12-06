import SlabHeat3D.RegularCoareaUnique
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 before (54). The normalized regular graph prescription has a
unique finite solution, and the entire family tends to it from the right. -/
theorem regular_resonance_limit {ν : ℝ} (p : 0<ν) :
    ∃ ρ : FiniteMeasure FreeWaves,IsRegularCoarea ν ρ ∧
      Tendsto (finiteResonance ν p) (𝓝[>] 0) (𝓝 ρ) := by
  obtain ⟨F,_,l,ρ,t⟩ := resonance_weak_compact p (L := 𝓝[>] 0) le_rfl
  have a := weak_regular_coarea p l t
  refine ⟨ρ,a,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro U h
  obtain ⟨G,_,d,σ,v⟩ := resonance_weak_compact p h
  have e := regular_coarea_unique p (weak_regular_coarea p (d.trans h) v) a
  rwa [e,U.unique d] at v

/-- The measure used in R1's prescribed form. Its graph characterization
and uniqueness do not refer to the microscopic current or to any width. -/
def regularResonance (ν : ℝ) (p : 0<ν) : FiniteMeasure FreeWaves :=
  (regular_resonance_limit p).choose

theorem regular_resonance_coarea {ν : ℝ} (p : 0<ν) :
    IsRegularCoarea ν (regularResonance ν p) :=
  (regular_resonance_limit p).choose_spec.1

theorem tendsto_regular_resonance {ν : ℝ} (p : 0<ν) :
    Tendsto (finiteResonance ν p) (𝓝[>] 0) (𝓝 (regularResonance ν p)) :=
  (regular_resonance_limit p).choose_spec.2

end
end SlabHeat3D
