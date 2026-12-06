import SlabHeat3D.FaceResponseClock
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

/-- Limit of the signed coefficient of the quadratic term only. -/
def faceSlope (ℓ α h : ℝ) := -(ℓ:ℂ)*tentSlope ℓ (α*ℓ) h

theorem face_slope_cont (ℓ α : ℝ) : Continuous (faceSlope ℓ α) :=
  continuous_const.mul (tent_slope_cont ..)

def faceWeightTerm (p : 0<ν) (ℓ α b h : ℝ) : H :=
  if b≤ℓ*h then faceSlope ℓ α h • faceDrive p ℓ (ℓ*h-b) else 0

/-- R13 (117) before changing the window variable to y=αℓh. -/
def faceWeight (p : 0<ν) (ℓ α δ B b : ℝ) :=
  ∫ h in Ioc δ B,faceWeightTerm p ℓ α b h

theorem face_weight_term_meas (p : 0<ν) (ℓ α : ℝ) :
    StronglyMeasurable (Function.uncurry (faceWeightTerm p ℓ α)) := by
  exact StronglyMeasurable.ite
    (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
    (((face_slope_cont ℓ α).comp continuous_snd).stronglyMeasurable.smul
      ((face_drive_meas p ℓ).comp_measurable
        ((measurable_const.mul measurable_snd).sub measurable_fst))) stronglyMeasurable_const

private theorem term_bound (p : 0<ν) (ℓ α b h : ℝ) :
    ‖faceWeightTerm p ℓ α b h‖≤‖faceSlope ℓ α h‖*(‖jointCollision p‖*(1/2)) := by
  unfold faceWeightTerm
  split
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (face_drive_bound p ℓ _) (norm_nonneg _)
  · rw [norm_zero]
    positivity

theorem face_weight_term_integrable (p : 0<ν) (ℓ α δ B b : ℝ) :
    IntegrableOn (faceWeightTerm p ℓ α b) (Ioc δ B) :=
  (((face_slope_cont ℓ α).norm.integrableOn_Ioc).mul_const _).mono'
    ((face_weight_term_meas p ℓ α).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (term_bound p ℓ α b))

theorem face_weight_parity (p : 0<ν) (ℓ α δ B b : ℝ) :
    faceWeight p ℓ α δ B b ∈ slabParity := by
  apply Submodule.starProjection_eq_self_iff.mp
  rw [faceWeight,←slabParity.starProjection.integral_comp_comm
    (face_weight_term_integrable p ℓ α δ B b)]
  apply integral_congr_ae
  filter_upwards with h
  apply Submodule.starProjection_eq_self_iff.mpr
  unfold faceWeightTerm
  split
  · exact slabParity.smul_mem _ (face_drive_parity p ℓ _)
  · exact slabParity.zero_mem

theorem face_weight_mem (p : 0<ν) (ℓ α δ B : ℝ) :
    MemLp (faceWeight p ℓ α δ B) 2 (volume.restrict (Ioc 0 (ℓ*B))) := by
  have m : StronglyMeasurable (faceWeight p ℓ α δ B) :=
    (face_weight_term_meas p ℓ α).integral_prod_right'
  apply MemLp.of_bound m.aestronglyMeasurable
    (∫ h in Ioc δ B,‖faceSlope ℓ α h‖*(‖jointCollision p‖*(1/2)))
  exact ae_of_all _ fun b => norm_integral_le_of_norm_le
    (((face_slope_cont ℓ α).norm.integrableOn_Ioc).mul_const _) (ae_of_all _ (term_bound p ℓ α b))

def faceWeightVector (p : 0<ν) (ℓ α δ B : ℝ) : ParityTimeSpace (ℓ*B) :=
  ((face_weight_mem p ℓ α δ B).continuousLinearMap_comp slabParity.orthogonalProjection).toLp _

theorem face_weight_ae (p : 0<ν) (ℓ α δ B : ℝ) :
    (fun b => (faceWeightVector p ℓ α δ B b : H)) =ᵐ[volume.restrict (Ioc 0 (ℓ*B))]
      faceWeight p ℓ α δ B := by
  filter_upwards [((face_weight_mem p ℓ α δ B).continuousLinearMap_comp
    slabParity.orthogonalProjection).coeFn_toLp] with b e
  exact (congrArg (fun x : slabParity => (x : H)) e).trans
    (Submodule.starProjection_eq_self_iff.mpr (face_weight_parity p ℓ α δ B b))

end
end SlabHeat3D
