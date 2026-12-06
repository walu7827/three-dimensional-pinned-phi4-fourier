import SlabHeat3D.FaceTimeWindow
import SlabHeat3D.FaceWeightScale
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

private theorem pair_flip (f g : H) : responsePair f g=responsePair g f :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private theorem weight_pair (p : 0<ν) (ℓ α δ B b : ℝ) (f : H) :
    responsePair (faceWeight p ℓ α δ B b) f=
      ∫ h in Ioc δ B,faceSlope ℓ α h*
        (if b≤ℓ*h then responsePair (faceDrive p ℓ (ℓ*h-b)) f else 0) := by
  rw [pair_flip,response_pair_dual,faceWeight,←ContinuousLinearMap.integral_comp_comm _
    (face_weight_term_integrable p ℓ α δ B b)]
  apply integral_congr_ae
  filter_upwards with h
  rw [←response_pair_dual,pair_flip,faceWeightTerm]
  split
  · exact response_pair_smul ..
  · rw [mul_zero,pair_flip,response_pair_dual,map_zero]

/-- The same projected response is used in both weak equations. -/
def parityTimeResponse (T : ℝ) {y : ℝ → H} (c : ContinuousOn y (Ici 0)) : ParityTimeSpace T :=
  ((slab_time_mem T c).continuousLinearMap_comp slabParity.orthogonalProjection).toLp _

theorem parity_time_response_ae (T : ℝ) {y : ℝ → H} (c : ContinuousOn y (Ici 0)) :
    ⇑(parityTimeResponse T c) =ᵐ[volume.restrict (Ioc 0 T)]
      fun b => slabParity.orthogonalProjection (y b) :=
  ((slab_time_mem T c).continuousLinearMap_comp slabParity.orthogonalProjection).coeFn_toLp

theorem face_weight_pair (p : 0<ν) (hl : 0<ℓ) (hd : 0<δ) (B α : ℝ)
    {y : ℝ → H} (c : Continuous y) :
    parityTimePair (faceWeightVector p ℓ α δ B) (parityTimeResponse (ℓ*B) c.continuousOn)=
      ∫ h in Ioc δ B,faceSlope ℓ α h*faceTimeRead p ℓ y h := by
  refine Eq.trans ?_ (face_time_window p hl hd B c (face_slope_cont ℓ α)).2.2
  apply integral_congr_ae
  filter_upwards [face_weight_ae p ℓ α δ B,parity_time_response_ae (ℓ*B) c.continuousOn]
    with b a e
  rw [a,e,Submodule.coe_orthogonalProjection_apply,
    slab_projection_pair (face_weight_parity p ℓ α δ B b),weight_pair]

end
end SlabHeat3D
