import SlabHeat3D.CollisionPhaseGraph
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem slice_integral {U : Set CollisionBox} (u : IsOpen U)
    (g : CollisionBox → ℝ≥0∞) (m : Measurable g) :
    (∫⁻ x in U,g x)=∫⁻ z : CollisionBase,
      ∫⁻ t in (fun a => (a,z)) ⁻¹' U,g (t,z) := by
  rw [←lintegral_indicator u.measurableSet,Measure.volume_eq_prod,
    lintegral_prod_symm _ (m.indicator u.measurableSet).aemeasurable]
  apply lintegral_congr
  intro z
  have mI : MeasurableSet ((fun t : ℝ => (t,z)) ⁻¹' U) :=
    u.measurableSet.preimage (measurable_id.prodMk measurable_const)
  rw [←lintegral_indicator mI]
  exact lintegral_congr fun _ => (Set.indicator_comp_right (fun a => (a,z))).symm

/-- The coarea Jacobian in a regular graph chart. For each fixed set of
eight angles, change the ninth angle to the phase. The chart need not
be a product and no boundary term is dropped. -/
theorem collision_graph_jacobian {φ : CollisionBox → ℝ} (c : ContDiff ℝ ⊤ φ)
    (e : OpenPartialHomeomorph CollisionBox CollisionBox)
    (eq : ∀ x,e x=(φ x,x.2)) (g : CollisionBox → ℝ≥0∞) (m : Measurable g) :
    (∫⁻ y in e.target,g y)=
      ∫⁻ x in e.source,ENNReal.ofReal |phasePartial φ x| * g (e x) := by
  have ce : Continuous e := by
    rw [show (e : CollisionBox → CollisionBox)=fun x => (φ x,x.2) from funext eq]
    exact c.continuous.prodMk continuous_snd
  rw [slice_integral e.open_target g m,slice_integral e.open_source (fun x => ENNReal.ofReal |phasePartial φ x| * g (e x))
    ((phasePartial_continuous c).abs.measurable.ennreal_ofReal.mul (m.comp ce.measurable))]
  apply lintegral_congr
  intro z
  let I := (fun t => (t,z)) ⁻¹' e.source
  let F := fun t => φ (t,z)
  have mi : MeasurableSet I := e.open_source.measurableSet.preimage
    (measurable_id.prodMk measurable_const)
  have inj : Set.InjOn F I := by
    intro a ha b hb v
    have h : e (a,z)=e (b,z) := by rw [eq,eq]; exact Prod.ext v rfl
    exact congrArg Prod.fst (e.injOn ha hb h)
  have im : (fun a => (a,z)) ⁻¹' e.target=F '' I := by
    ext a
    constructor
    · intro h
      have q : (φ (e.symm (a,z)),(e.symm (a,z)).2)=(a,z) :=
        (eq _).symm.trans (e.right_inv h)
      have t : ((e.symm (a,z)).1,z)=e.symm (a,z) :=
        Prod.ext rfl (Prod.mk.inj q).2.symm
      exact ⟨_,show ((e.symm (a,z)).1,z) ∈ e.source by rw [t]; exact e.map_target h,
        by unfold F; rw [t]; exact (Prod.mk.inj q).1⟩
    · rintro ⟨t,ht,rfl⟩
      have a := e.map_source (show (t,z) ∈ e.source from ht)
      rw [eq] at a
      exact a
  have d : ∀ t ∈ I,HasDerivWithinAt F (phasePartial φ (t,z)) I t := by
    intro t _
    exact (((c.differentiable (by simp)) (t,z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).hasDerivWithinAt
  rw [im,lintegral_image_eq_lintegral_abs_deriv_mul mi d inj (fun a => g (a,z))]
  simp only [eq,F,I]

end
end SlabHeat3D
