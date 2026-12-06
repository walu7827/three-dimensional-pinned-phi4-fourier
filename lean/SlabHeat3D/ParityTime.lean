import SlabHeat3D.ParitySymbols
import SlabHeat3D.ProjectedTransport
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

/-- The time space of (116)–(119) with values in the spatial parity subspace. -/
abbrev ParityTimeSpace (T : ℝ) := Lp slabParity 2 (volume.restrict (Ioc 0 T))

def parityTimePair {T : ℝ} (φ y : ParityTimeSpace T) : ℂ :=
  ∫ t in Ioc 0 T,responsePair (φ t) (y t)

def parityProduct (T : ℝ) {ψ : ℝ → ℂ} (c : Continuous ψ) (g : C(PacketPoint,ℂ)) :
    ParityTimeSpace T :=
  ((slab_product_mem T c g).continuousLinearMap_comp slabParity.orthogonalProjection).toLp _

theorem parity_product_ae (T : ℝ) {ψ : ℝ → ℂ} (c : Continuous ψ)
    {g : C(PacketPoint,ℂ)} (hg : SlabTestParity g) :
    (fun t => (parityProduct T c g t : H)) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => ψ t • (response_test_mem g).toLp _ := by
  filter_upwards [((slab_product_mem T c g).continuousLinearMap_comp
    slabParity.orthogonalProjection).coeFn_toLp] with t e
  change parityProduct T c g t=slabParity.orthogonalProjection _ at e
  rw [e,Submodule.coe_orthogonalProjection_apply,map_smul,
    Submodule.starProjection_eq_self_iff.mpr (slab_test_mem hg)]

def parityWeakVector (p : 0<ν) (ℓ B : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    ParityTimeSpace (ℓ*B) :=
  ((slab_weak_mem p ℓ B c).continuousLinearMap_comp slabParity.orthogonalProjection).toLp _

/-- Only the projected response enters, even inside the time integral. -/
theorem parity_weak_ae (p : 0<ν) (hl : 0<ℓ) (B : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0)) :
    (fun t => (parityWeakVector p ℓ B c t : H)) =ᵐ[volume.restrict (Ioc 0 (ℓ*B))]
      fun t => slabParity.starProjection (h t)+slabVolterra p ℓ (slabParity.starProjection ∘ h) t-
        zeroCollisionVector ν ℓ t := by
  filter_upwards [((slab_weak_mem p ℓ B c).continuousLinearMap_comp
    slabParity.orthogonalProjection).coeFn_toLp] with t e
  exact (congrArg (fun z : slabParity => (z : H)) e).trans (project_weak_vector p hl c t)

theorem parity_weak_pair (p : 0<ν) (ℓ B : ℝ) {h : ℝ → H} (c : ContinuousOn h (Ici 0))
    {ψ : ℝ → ℂ} (cp : Continuous ψ) {g : C(PacketPoint,ℂ)} (hg : SlabTestParity g) :
    parityTimePair (parityProduct (ℓ*B) cp g) (parityWeakVector p ℓ B c)=
      slabTimePair ((slab_product_mem (ℓ*B) cp g).toLp _) ((slab_weak_mem p ℓ B c).toLp _) := by
  apply integral_congr_ae
  filter_upwards [parity_product_ae (ℓ*B) cp hg,(slab_product_mem (ℓ*B) cp g).coeFn_toLp,
    ((slab_weak_mem p ℓ B c).continuousLinearMap_comp slabParity.orthogonalProjection).coeFn_toLp,
    (slab_weak_mem p ℓ B c).coeFn_toLp] with t a b d e
  change parityWeakVector p ℓ B c t=slabParity.orthogonalProjection _ at d
  rw [a,b,d,e,Submodule.coe_orthogonalProjection_apply]
  exact slab_projection_pair (slabParity.smul_mem _ (slab_test_mem hg)) _

end
end SlabHeat3D
