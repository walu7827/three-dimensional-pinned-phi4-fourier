import SlabHeat3D.SlabLegLaw
import SlabHeat3D.SlabRayReverse
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν a : ℝ}
local notation "ρ" => cellLaw.prod waveLaw
local notation "λ₀" => Measure.prod (volume : Measure ℝ) waveLaw

private theorem cell_closed :
    ρ=(λ₀).restrict (Icc (0:ℝ) 1 ×ˢ univ) := by
  unfold cellLaw
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc,Measure.restrict_prod_eq_prod_univ]

/-- On the actual slab the j-th outgoing region lands in the j-th
backward region. These regions are disjoint, so summing over all hits
preserves the original dX dk. -/
theorem slab_ray_law (p : 0<ν) (ha : 0≤a) (s : Bool) :
    MeasurePreserving (slabRay ν s a) ρ ρ := by
  have m : Measurable (slabRay ν s a) := slab_ray_meas ν s measurable_const measurable_id
  refine ⟨m,Measure.eq_of_le_of_measure_univ_eq ?_ (by rw [Measure.map_apply m MeasurableSet.univ,
    preimage_univ])⟩
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply m hE]
  let S := Icc (0:ℝ) 1 ×ˢ (univ : Set SlabWave)
  let D := fun j : ℕ => (E ∩ S) ∩ (rayCount ν (!s) a ⁻¹' {j})
  have b : Measurable (rayCount ν (!s) a) := ray_count_meas ν (!s) measurable_const measurable_id
  have d (j) : MeasurableSet (D j) :=
    (hE.inter (measurableSet_Icc.prod MeasurableSet.univ)).inter (b (measurableSet_singleton j))
  have v : Pairwise (Function.onFun Disjoint D) := by
    intro j k h
    exact Set.disjoint_left.mpr fun _ u w => h ((show _=j from u.2).symm.trans w.2)
  let G := fun j => rayLegMap ν s a j ⁻¹' D j
  have c : ρ (slabRay ν s a ⁻¹' E)≤ρ (⋃ j,G j) := by
    apply measure_mono_ae
    filter_upwards [frequency_regular] with x hx
    intro e
    exact mem_iUnion.mpr ⟨rayCount ν s a x,⟨e,(slab_ray_bounds p ha s hx).1,mem_univ _⟩,
      (slab_ray_reverse ν a s hx).1⟩
  have l : ρ≤λ₀ := by rw [cell_closed]; exact Measure.restrict_le_self
  refine c.trans ((l _).trans ((measure_iUnion_le G).trans ?_))
  have t (j) : (λ₀) (G j)=(λ₀) (D j) :=
    (ray_leg_law ν s a j).measure_preimage (d j).nullMeasurableSet
  simp_rw [t]
  rw [←measure_iUnion v d,cell_closed,Measure.restrict_apply hE]
  exact measure_mono (iUnion_subset fun j => inter_subset_left)

end
end SlabHeat3D
