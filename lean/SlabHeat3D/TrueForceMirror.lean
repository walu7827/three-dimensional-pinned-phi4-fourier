import SlabHeat3D.PacketMirrorTest
import SlabHeat3D.GibbsDegreeParity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

local notation "Ph" => Phase n M

private theorem mirror_energy (ν e : ℝ) (x : Ph) :
    hamiltonian ν 1 e (slabReflection x).1 (slabReflection x).2=
      hamiltonian ν 1 e x.1 x.2 := by
  have h : (∑ j : Fin n,∑ a : Face M,
      (x.1 (j.succ.rev,a)-x.1 (j.castSucc.rev,a))^2)=
      ∑ j : Fin n,∑ a : Face M,(x.1 (j.succ,a)-x.1 (j.castSucc,a))^2 := by
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp (Fin.revPerm (n:=n))
      (fun j : Fin n => ∑ a : Face M,(x.1 (j.succ,a)-x.1 (j.castSucc,a))^2))
    intro j _
    exact sum_congr rfl fun a _ => by rw [Fin.rev_succ,Fin.rev_castSucc]; exact sub_sq_comm _ _
  unfold hamiltonian potential slabReflection
  dsimp only [Function.comp_apply]
  congr 1
  · exact mirrorSite.sum_comp (fun i : I => x.2 i^2/2)
  congr 1
  · exact mirrorSite.sum_comp (fun i : I => ν^2*x.1 i^2/2+e*x.1 i^4/4)
  congr 1
  exact congrArg₂ (·+·) h (mirrorSite.sum_comp (fun i : I =>
    (x.1 (i.1,shiftY i.2)-x.1 i)^2+(x.1 (i.1,shiftZ i.2)-x.1 i)^2))

theorem true_slab_reflection (ν e : ℝ) :
    MeasurePreserving (slabReflection (n:=n) (M:=M)) (gibbs n M ν 1 e) (gibbs n M ν 1 e) := by
  have v : MeasurePreserving (fun x : Field n M => x ∘ mirrorSite) volume volume := by
    have a := volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) mirrorSite.symm
    have b : (fun x : Field n M => x ∘ mirrorSite)=
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) mirrorSite.symm) := by
      funext x j
      obtain ⟨i,rfl⟩ := mirrorSite.symm.surjective j
      change x (mirrorSite (mirrorSite.symm i))=Equiv.piCongrLeft
        (fun _ : I => ℝ) mirrorSite.symm x (mirrorSite.symm i)
      rw [Equiv.apply_symm_apply,Equiv.piCongrLeft_apply_apply]
    exact b.symm ▸ a
  have m : MeasurePreserving (slabReflection (n:=n) (M:=M)) volume volume := v.prod v
  let w := fun x : Ph => ENNReal.ofReal (weight ν 1 e x.1 x.2/partition n M ν 1 e)
  have mw : Measurable w := ((weight_continuous ν 1 e).measurable.div_const _).ennreal_ofReal
  have ew (x : Ph) : w (slabReflection x)=w x := by
    simp only [w,weight,mirror_energy]
  refine ⟨m.measurable,?_⟩
  change Measure.map slabReflection (volume.withDensity w)=volume.withDensity w
  ext A hA
  rw [Measure.map_apply m.measurable hA,withDensity_apply _ (m.measurable hA),withDensity_apply _ hA,
    ←lintegral_indicator (m.measurable hA),←lintegral_indicator hA]
  have eq : (slabReflection ⁻¹' A).indicator w=fun x => A.indicator w (slabReflection x) := by
    funext x
    by_cases h : slabReflection x∈A <;> simp [Set.indicator,h,ew]
  rw [eq]
  exact m.lintegral_comp (mw.indicator hA)

end
end SlabHeat3D
