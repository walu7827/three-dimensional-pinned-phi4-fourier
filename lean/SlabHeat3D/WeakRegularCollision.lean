import SlabHeat3D.CollisionWeakCutoff
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 before (54). Every weak limit gives zero mass to the critical
set of the actual phase. First discard singular dispersion legs, then
use a countable subcover of the remaining critical points. -/
theorem weak_regular_collision {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),fderiv ℝ (collisionChart ν k) 0≠0 := by
  let E := {k | fderiv ℝ (collisionChart ν k) 0=0}
  let S := {k ∈ E | (dispersionHessian ν (collisionWaves k 3)).det≠0}
  have local_null (k : S) : ∃ V : Set FreeWaves,IsOpen V ∧ k.val ∈ V ∧
      (ρ : Measure FreeWaves) (V ∩ E)=0 := by
    obtain ⟨C⟩ := collision_morse_splitting p k.val k.property.2 k.property.1
    exact weak_critical_patch p l t C
  choose V o v n using local_null
  have cover : S ⊆ ⋃ k,V k := fun k hk => Set.mem_iUnion.mpr ⟨⟨k,hk⟩,v ⟨k,hk⟩⟩
  obtain ⟨I,hI,sub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover V o cover
  letI : Countable I := hI.to_subtype
  have null : (ρ : Measure FreeWaves) S=0 := by
    refine measure_mono_null ?_ (measure_iUnion_null (fun i : I => n i.val))
    intro k hk
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (sub hk)
    obtain ⟨a,b⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,a⟩,b,hk.1⟩
  have outside : ∀ᵐ k ∂(ρ : Measure FreeWaves),k ∉ S := by
    simpa [ae_iff] using null
  filter_upwards [weak_regular_legs p l t,outside] with k hk h
  exact fun e => h ⟨e,hk 3⟩

end
end SlabHeat3D
