import SlabHeat3D.AxisPull
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ : ℝ}

/-- Mirror odd and even in each transverse wave, in the original dX dk. -/
def slabParity : Submodule ℂ H :=
  ⨅ i : Option Bool,LinearMap.ker ((axisPull i).toLinearMap-axisSign i • LinearMap.id)

theorem mem_slab_parity (f : H) :
    f ∈ slabParity ↔ ∀ i,axisPull i f=axisSign i • f := by
  simp only [slabParity,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  rfl

theorem slab_parity_closed : IsClosed (slabParity : Set H) := by
  have e : (slabParity : Set H)=⋂ i : Option Bool,{f : H | axisPull i f=axisSign i • f} := by
    ext f
    rw [mem_iInter]
    exact mem_slab_parity f
  rw [e]
  exact isClosed_iInter fun i => isClosed_eq (axisPull i).continuous (continuous_const.smul continuous_id)

instance slabParityComplete : CompleteSpace slabParity := slab_parity_closed.completeSpace_coe

def axisPart (i : Option Bool) : H →L[ℂ] H :=
  (1/2:ℂ) • (ContinuousLinearMap.id ℂ H + axisSign i • (axisPull i).toContinuousLinearMap)

theorem axis_part_apply (i : Option Bool) (f : H) :
    axisPart i f=(1/2:ℂ) • (f+axisSign i • axisPull i f) := rfl

private theorem part_same (i : Option Bool) (f : H) :
    axisPull i (axisPart i f)=axisSign i • axisPart i f := by
  rw [axis_part_apply,map_smul,map_add,map_smul,axis_pull_twice]
  cases i <;> simp only [axisSign] <;> module

private theorem part_other (i j : Option Bool) {f : H} (e : axisPull i f=axisSign i • f) :
    axisPull i (axisPart j f)=axisSign i • axisPart j f := by
  rw [axis_part_apply,map_smul,map_add,map_smul,axis_pull_comm i j,e,map_smul]
  module

private theorem part_inner (i : Option Bool) (f : H) {g : H} (h : g ∈ slabParity) :
    ⟪axisPart i f,g⟫_ℂ=⟪f,g⟫_ℂ := by
  have e : ⟪axisPull i f,g⟫_ℂ=⟪f,axisPull i g⟫_ℂ := by
    simpa only [axis_pull_twice] using (axisPull i).inner_map_map f (axisPull i g)
  rw [axis_part_apply,inner_smul_left,inner_add_left,inner_smul_left,e,
    (mem_slab_parity g).mp h i,inner_smul_right]
  have two : conj (2:ℂ)=2 := by rw [map_ofNat]
  cases i <;> simp [axisSign,two] <;> ring

/-- The orthogonal projection used to read hₙ, with its pointwise
construction for projecting the polynomial tests in R13 §6. -/
theorem slab_projection_formula (f : H) :
    slabParity.starProjection f=axisPart none (axisPart (some true) (axisPart (some false) f)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (mem_slab_parity _).mpr
    rintro (_|(_|_))
    · exact part_same _ _
    · exact part_other _ _ (part_other _ _ (part_same _ _))
    · exact part_other _ _ (part_same _ _)
  · intro g h
    rw [inner_sub_left,part_inner _ _ h,part_inner _ _ h,part_inner _ _ h,sub_self]

theorem slab_projection_pair {f : H} (hf : f ∈ slabParity) (y : H) :
    responsePair f (slabParity.starProjection y)=responsePair f y := by
  have h : star f ∈ slabParity := by
    apply (mem_slab_parity _).mpr
    intro i
    apply Lp.ext
    have t := axis_pull_ae i f
    rw [(mem_slab_parity f).mp hf i] at t
    filter_upwards [axis_pull_ae i (star f),(axis_point_law i).quasiMeasurePreserving.ae
      (Lp.coeFn_star f),t,Lp.coeFn_smul (axisSign i) f,Lp.coeFn_star f,
      Lp.coeFn_smul (axisSign i) (star f)] with x a b c d e g
    simp only [Function.comp_apply] at a c
    rw [a,b,Pi.star_apply,←c,d,g,Pi.smul_apply,Pi.smul_apply,e,Pi.star_apply]
    cases i <;> simp [axisSign]
  have t := Submodule.inner_right_of_mem_orthogonal h
    (Submodule.sub_starProjection_mem_orthogonal (K:=slabParity) y)
  rw [inner_sub_right] at t
  rw [response_pair_dual,response_pair_dual,InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  exact (sub_eq_zero.mp t).symm

end
end SlabHeat3D
