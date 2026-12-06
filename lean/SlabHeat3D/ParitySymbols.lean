import SlabHeat3D.SlabProjection
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

/-- The spatial parities of the product tests in R13 (116). -/
def SlabTestParity (g : C(PacketPoint,ℂ)) : Prop :=
  ∀ i x,x.1 ∈ Icc (0:ℝ) 1 → g (axisPoint i x)=axisSign i*g x

theorem slab_test_mirror {g : C(PacketPoint,ℂ)} (hg : SlabTestParity g) : MirrorOddSymbol g := by
  intro x hx
  exact (hg none x hx).trans (neg_one_mul _)

theorem slab_test_mem {g : C(PacketPoint,ℂ)} (hg : SlabTestParity g) :
    (response_test_mem g).toLp _ ∈ slabParity := by
  apply (mem_slab_parity _).mpr
  intro i
  apply Lp.ext
  let f := (response_test_mem g).toLp _
  filter_upwards [frequency_regular,axis_pull_ae i f,(response_test_mem g).coeFn_toLp,
    (axis_point_law i).quasiMeasurePreserving.ae (response_test_mem g).coeFn_toLp,
    Lp.coeFn_smul (axisSign i) f] with x hx a b c d
  exact a.trans (c.trans ((hg i x (Ioo_subset_Icc_self hx.1)).trans
    ((congrArg (axisSign i * ·) b.symm).trans d.symm)))

def axisSymbol (i : Option Bool) (g : C(PacketPoint,ℂ)) : C(PacketPoint,ℂ) :=
  ⟨fun x => (1/2:ℂ)*(g x+axisSign i*g (axisPoint i x)),by
    have t : Continuous (axisPoint i) := by
      unfold axisPoint
      rcases i with _|(_|_) <;> simp only [axisPosition,axisWave,reflectNormal] <;> fun_prop
    fun_prop⟩

def paritySymbol (g : C(PacketPoint,ℂ)) :=
  axisSymbol none (axisSymbol (some true) (axisSymbol (some false) g))

theorem parity_symbol_sign (g : C(PacketPoint,ℂ)) : SlabTestParity (paritySymbol g) := by
  have a (i : Option Bool) (f : C(PacketPoint,ℂ)) (x) :
      axisSymbol i f (axisPoint i x)=axisSign i*axisSymbol i f x := by
    simp only [axisSymbol,ContinuousMap.coe_mk,axis_twice i x]
    cases i <;> simp only [axisSign] <;> ring
  have b (i j : Option Bool) {f : C(PacketPoint,ℂ)}
      (e : ∀ x,f (axisPoint i x)=axisSign i*f x) (x) :
      axisSymbol j f (axisPoint i x)=axisSign i*axisSymbol j f x := by
    simp only [axisSymbol,ContinuousMap.coe_mk,axis_comm j i x,e]
    ring
  rintro (_|(_|_)) x _
  · exact a _ _ x
  · exact b _ _ (b _ _ (a _ _)) x
  · exact b _ _ (a _ _) x

private theorem part_class (i : Option Bool) (g : C(PacketPoint,ℂ)) :
    (response_test_mem (axisSymbol i g)).toLp _=axisPart i ((response_test_mem g).toLp _) := by
  let f := (response_test_mem g).toLp _
  rw [axis_part_apply]
  apply Lp.ext
  filter_upwards [(response_test_mem (axisSymbol i g)).coeFn_toLp,
    Lp.coeFn_smul (1/2:ℂ) (f+axisSign i • axisPull i f),Lp.coeFn_add f (axisSign i • axisPull i f),
    Lp.coeFn_smul (axisSign i) (axisPull i f),axis_pull_ae i f,
    (response_test_mem g).coeFn_toLp,
    (axis_point_law i).quasiMeasurePreserving.ae (response_test_mem g).coeFn_toLp]
      with x a b c d e u v
  change _= ((1/2:ℂ) • (f+axisSign i • axisPull i f) : H) x
  change f x=g x at u
  change f (axisPoint i x)=g (axisPoint i x) at v
  rw [a,b,Pi.smul_apply,c,Pi.add_apply,d,Pi.smul_apply,e,Function.comp_apply,u,v]
  rfl

theorem parity_symbol_class (g : C(PacketPoint,ℂ)) :
    (response_test_mem (paritySymbol g)).toLp _=slabParity.starProjection ((response_test_mem g).toLp _) := by
  rw [paritySymbol,part_class,part_class,part_class,slab_projection_formula]

end
end SlabHeat3D
