import SlabHeat3D.PacketMirrorTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "I" => Site n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

/-- Reflection exchanges the two faces of the actual Hartree reference law. -/
theorem mirror_reference :
    MeasurePreserving (slabReflection (n:=n) (M:=M)) ρ ρ := by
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
  let K := physicalHartree n M p zero_le_one he s
  have k : K.submatrix mirrorSite mirrorSite=K := by
    unfold K physicalHartree
    rw [←hartree_matrix_mirror]
    exact congrArg (hartreeMatrix ν 1 e) (funext (physical_hartree_mirror p zero_le_one he s))
  let w := fun x : Ph => ENNReal.ofReal ((W).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)*
    Real.exp (-(x.1 ⬝ᵥ (K *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2))
  have mw : Measurable w := by
    unfold w dotProduct Matrix.mulVec
    fun_prop
  have ew : (fun x => w (slabReflection x))=w := by
    funext x
    have h := Matrix.submatrix_mulVec_equiv K (x.1 ∘ mirrorSite) mirrorSite mirrorSite
    rw [k,show (x.1 ∘ mirrorSite) ∘ mirrorSite.symm=x.1 by ext i; simp] at h
    unfold w slabReflection
    dsimp only
    rw [h,show (x.1 ∘ mirrorSite) ⬝ᵥ ((K *ᵥ x.1) ∘ mirrorSite)=x.1 ⬝ᵥ (K *ᵥ x.1) from
      mirrorSite.sum_comp (fun i => x.1 i*(K *ᵥ x.1) i),
      show (x.2 ∘ mirrorSite) ⬝ᵥ (x.2 ∘ mirrorSite)=x.2 ⬝ᵥ x.2 from
      mirrorSite.sum_comp (fun i => x.2 i*x.2 i)]
  refine ⟨m.measurable,?_⟩
  rw [reference_density p zero_le_one he s]
  have h := map_weight volume m.measurable mw
  rw [ew,m.map_eq] at h
  exact h

end
end SlabHeat3D
