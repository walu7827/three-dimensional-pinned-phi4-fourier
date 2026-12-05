import SlabHeat3D.RegularCoareaLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem coarea_patch_le {ν : ℝ} {ρ σ : FiniteMeasure FreeWaves}
    (a : IsRegularCoarea ν ρ) (b : IsRegularCoarea ν σ) {k : FreeWaves}
    (C : RegularCollisionChart ν k) :
    (ρ : Measure FreeWaves).restrict (collisionPatch C)≤
      (σ : Measure FreeWaves).restrict (collisionPatch C) := by
  apply Measure.le_iff.mpr
  intro S m
  rw [Measure.restrict_apply m,Measure.restrict_apply m,
    (m.inter (collision_patch_open C).measurableSet).measure_eq_iSup_isCompact,
    (S ∩ collisionPatch C).measure_eq_iInf_isOpen (σ : Measure FreeWaves)]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun h =>
    le_iInf₂ fun U u => le_iInf fun o => ?_
  have t : K ⊆ U ∩ collisionPatch C := fun _ hx => ⟨u (sub hx),(sub hx).2⟩
  obtain ⟨V,v,i,j⟩ := h.exists_isOpen_closure_subset
    ((o.inter (collision_patch_open C)).mem_nhdsSet.mpr t)
  obtain ⟨f,one,zero,_,ran⟩ := exists_continuous_one_zero_of_isCompact h v.isClosed_compl
    (Set.disjoint_left.mpr (fun _ hx hy => hy (i hx)))
  have support : Function.support f ⊆ V := by
    intro x hx
    by_contra n
    exact hx (zero (show x ∈ Vᶜ from n))
  have s := support.trans (subset_closure (s := V))
  have r : closure V ⊆ collisionPatch C := fun _ hx => (j hx).2
  have eq := (ENNReal.mul_right_inj collision_angular_volume_pos.ne'
    collision_angular_volume_ne_top).mp
      ((a.2 k C _ (isClosed_closure.isCompact) r f f.continuous s ran).trans
        (b.2 k C _ (isClosed_closure.isCompact) r f f.continuous s ran).symm)
  rw [←lintegral_indicator_one h.measurableSet,←lintegral_indicator_one o.measurableSet]
  refine le_trans ?_ (le_trans eq.le ?_)
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx,show f x=1 from one hx]
    · simp [hx]
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (ran x).2).trans_eq ENNReal.ofReal_one
    · have z : f x=0 := not_ne_iff.mp (fun n => hx (j (s n)).1)
      simp [hx,z]

/-- Graph densities determine the entire finite measure. Only the
regular set is covered. Its complement is null for both measures. -/
theorem regular_coarea_unique {ν : ℝ} (p : 0<ν) {ρ σ : FiniteMeasure FreeWaves}
    (a : IsRegularCoarea ν ρ) (b : IsRegularCoarea ν σ) : ρ=σ := by
  let S := {k | fderiv ℝ (collisionChart ν k) 0≠0}
  let C := fun k : S => Classical.choice (regular_collision_chart p k.val k.property)
  let V := fun k : S => collisionPatch (C k)
  have cover : S ⊆ ⋃ k,V k := fun k hk =>
    Set.mem_iUnion.mpr ⟨⟨k,hk⟩,collision_patch_center (C ⟨k,hk⟩)⟩
  obtain ⟨I,hI,d⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    V (fun k => collision_patch_open (C k)) cover
  letI : Countable I := hI.to_subtype
  have s : S ⊆ ⋃ i : I,V i.val := by
    intro k hk
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp (d hk)
    obtain ⟨m,n⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨⟨j,m⟩,n⟩
  apply FiniteMeasure.toMeasure_injective
  rw [←Measure.restrict_eq_self_of_ae_mem (a.1.mono (fun _ h => s h)),
      ←Measure.restrict_eq_self_of_ae_mem (b.1.mono (fun _ h => s h))]
  exact Measure.restrict_iUnion_congr.mpr fun i => le_antisymm
    (coarea_patch_le a b (C i.val)) (coarea_patch_le b a (C i.val))

end
end SlabHeat3D
