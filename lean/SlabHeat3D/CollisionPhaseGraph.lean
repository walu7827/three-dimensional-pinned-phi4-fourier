import SlabHeat3D.CollisionGraphAxes
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The derivative in the selected original angular coordinate. -/
def phasePartial (φ : CollisionBox → ℝ) (x : CollisionBox) :=
  fderiv ℝ φ x (1,0)

theorem phasePartial_continuous {φ : CollisionBox → ℝ} (c : ContDiff ℝ ⊤ φ) :
    Continuous (phasePartial φ) :=
  (c.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem triangular_bijective (L : CollisionBox →L[ℝ] ℝ) (n : L (1,0)≠0) :
    Function.Bijective (fun x => (L x,x.2)) := by
  have e (a : ℝ) (z : CollisionBase) : L (a,z)=a*L (1,0)+L (0,z) := by
    rw [show (a,z)=a • ((1,0):CollisionBox)+(0,z) by simp [Prod.mk_add_mk],
      map_add,map_smul,smul_eq_mul]
  constructor
  · rintro ⟨a,z⟩ ⟨b,w⟩ h
    change (L (a,z),z)=(L (b,w),w) at h
    obtain ⟨q,rfl⟩ := Prod.mk.inj h
    rw [e a z,e b z] at q
    rw [mul_right_cancel₀ n (add_right_cancel q)]
  · rintro ⟨b,z⟩
    exact ⟨((b-L (0,z))/L (1,0),z),Prod.ext
      (show L ((b-L (0,z))/L (1,0),z)=b by rw [e,div_mul_cancel₀ _ n]; ring) rfl⟩

/-- Use the phase itself as the first coordinate. The source can be
shrunk inside any prescribed angular neighbourhood of zero. -/
theorem phase_graph_chart {φ : CollisionBox → ℝ} (c : ContDiff ℝ ⊤ φ)
    (n : phasePartial φ 0≠0) {B : Set CollisionBox} (b : B ∈ 𝓝 0) :
    ∃ e : OpenPartialHomeomorph CollisionBox CollisionBox,
      (∀ x,e x=(φ x,x.2)) ∧ 0 ∈ e.source ∧ e.source ⊆ B ∧
        ∀ x ∈ e.source,phasePartial φ x≠0 := by
  let F := fun x => (φ x,x.2)
  let D := (fderiv ℝ φ 0).prod (ContinuousLinearMap.snd ℝ ℝ CollisionBase)
  let E := (LinearEquiv.ofBijective D.toLinearMap (triangular_bijective _ n)).toContinuousLinearEquiv
  have d : HasStrictFDerivAt F (E : CollisionBox →L[ℝ] CollisionBox) 0 :=
    (c.contDiffAt.hasStrictFDerivAt (by simp)).prodMk (hasStrictFDerivAt_snd)
  let T := d.toOpenPartialHomeomorph F
  have a : (phasePartial φ ⁻¹' ({0}ᶜ : Set ℝ)) ∈ 𝓝 (0:CollisionBox) :=
    (phasePartial_continuous c).continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds n)
  obtain ⟨U,h,o,z⟩ := mem_nhds_iff.mp (inter_mem b a)
  refine ⟨T.restrOpen U o,fun _ => rfl,?_,?_,?_⟩
  · exact ⟨d.mem_toOpenPartialHomeomorph_source,z⟩
  · exact fun _ hx => (h hx.2).1
  · exact fun _ hx => (h hx.2).2

end
end SlabHeat3D
