import SlabHeat3D.QuarticHessian
import SlabHeat3D.LinearRecord
import SlabHeat3D.FaceHeat

/-! The physical temperature derivative of the centered bath forcing and its
linearized equation on the original microscopic slab trajectory. -/
namespace SlabHeat3D
open Set Metric MeasureTheory Filter
open scoped NNReal Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Unit-amplitude bath record on one face. Its initial value is retained. -/
def unitFace (b : Bool) (z : PreparedSample n M) (t : ℝ) : Phase n M :=
  (0,fun i => if i.1 = (if b then Fin.last n else 0) then faceRecord z.2 b t i.2 else 0)

omit [NeZero M] in
private theorem unitFace_continuous (b : Bool) (z : PreparedSample n M) : Continuous (unitFace b z) := by
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  dsimp only
  split_ifs <;> first | exact (continuous_apply i.2).comp (faceRecord_continuous z.2 b) | exact continuous_const

omit [NeZero M] in
theorem actualDrive_faces (d : ℝ) (z : PreparedSample n M) (t : ℝ) :
    actualDrive d z t = Real.sqrt (2+d) • unitFace false z t + Real.sqrt (2-d) • unitFace true z t := by
  apply Prod.ext
  · simp [actualDrive,bathKick,unitFace]
  · ext i
    change (if i.1=0 then Real.sqrt (2*(1+d/2))*_ else 0) +
      (if i.1=Fin.last n then Real.sqrt (2*(1-d/2))*_ else 0) =
      Real.sqrt (2+d)*(if i.1=0 then faceRecord z.2 false t i.2 else 0) +
      Real.sqrt (2-d)*(if i.1=Fin.last n then faceRecord z.2 true t i.2 else 0)
    rw [show 2*(1+d/2)=2+d by ring,show 2*(1-d/2)=2-d by ring]
    split_ifs <;> simp

def bathTangent (z : PreparedSample n M) (t : ℝ) : Phase n M :=
  (1/(2*Real.sqrt 2)) • (unitFace false z t-unitFace false z 0) +
    (-1/(2*Real.sqrt 2)) • (unitFace true z t-unitFace true z 0)

omit [NeZero M] in
theorem bathTangent_continuous (z : PreparedSample n M) : Continuous (bathTangent z) :=
  (continuous_const.smul ((unitFace_continuous false z).sub continuous_const)).add
    (continuous_const.smul ((unitFace_continuous true z).sub continuous_const))

abbrev ThermalRecord (n M : ℕ) (T : ℝ≥0) := C(Icc (0:ℝ) (T:ℝ),Phase n M)

def bathRecord (d : ℝ) (T : ℝ≥0) (z : PreparedSample n M) : ThermalRecord n M T :=
  ⟨fun t => actualDrive d z t-actualDrive d z 0,
    ((actualDrive_continuous d z).comp continuous_subtype_val).sub continuous_const⟩

def tangentRecord (T : ℝ≥0) (z : PreparedSample n M) : ThermalRecord n M T :=
  ⟨fun t => bathTangent z t,(bathTangent_continuous z).comp continuous_subtype_val⟩

/-- Differentiation of the genuine pair of bath amplitudes in the uniform path norm. -/
theorem bathRecord_hasDerivAt (T : ℝ≥0) (z : PreparedSample n M) :
    HasDerivAt (fun d => bathRecord d T z) (tangentRecord T z) 0 := by
  let U (b : Bool) : ThermalRecord n M T := ⟨fun t => unitFace b z t-unitFace b z 0,
    ((unitFace_continuous b z).comp continuous_subtype_val).sub continuous_const⟩
  have hl : HasDerivAt (fun d : ℝ => Real.sqrt (2+d)) (1/(2*Real.sqrt 2)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (2:ℝ)).sqrt (by norm_num))
  have hr : HasDerivAt (fun d : ℝ => Real.sqrt (2-d)) (-1/(2*Real.sqrt 2)) 0 := by
    simpa using (((hasDerivAt_const (0:ℝ) (2:ℝ)).sub (hasDerivAt_id' (0:ℝ))).sqrt (by norm_num))
  have eq : (fun d => bathRecord d T z) = fun d => Real.sqrt (2+d) • U false + Real.sqrt (2-d) • U true := by
    funext d
    ext t : 1
    change actualDrive d z t-actualDrive d z 0 = Real.sqrt (2+d) • (unitFace false z t-unitFace false z 0) + Real.sqrt (2-d) • (unitFace true z t-unitFace true z 0)
    rw [actualDrive_faces,actualDrive_faces,smul_sub,smul_sub]
    abel
  rw [eq]
  exact (hl.smul_const (U false)).add (hr.smul_const (U true))

/-- The original microscopic trajectory has a linearized record for physical bath
bias. The growth rate uses the square root of the maximum original energy. -/
theorem physical_linearized_temperature {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) {R B : ℝ} (hB : 0≤B)
    (hR : ∀ t ∈ Icc 0 (T:ℝ), energy ν g ε (microPath ν g ε 0 z t) ≤ R)
    (hw : ∀ t ∈ Icc 0 (T:ℝ), ‖bathTangent z t‖ ≤ B) :
    ∃ Y : ℝ → Phase n M, ContinuousOn Y (Icc 0 (T:ℝ)) ∧
      (∀ t ∈ Icc 0 (T:ℝ), Y t = bathTangent z t +
        ∫ s in (0:ℝ)..t, fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z s) (Y s)) ∧
      ∀ t ∈ Icc 0 (T:ℝ), ‖Y t‖ ≤ B*Real.exp
        ((1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*Real.sqrt R)*t) := by
  have hc : Continuous (microPath ν g ε 0 z) :=
    (preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal
  have hd := (smooth_slabDrift (n:=n) (M:=M) ν g ε).fderiv_right (m:=∞) (by simp)
  apply linear_record_variation T.coe_nonneg _ (hd.continuous.comp hc) _ (bathTangent_continuous z)
    (by positivity) hB _ hw
  intro t ht
  apply (slabDrift_fderiv_le ν hg hε _).trans
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hR t ht)) (by positivity : 0 ≤ 6*Real.sqrt ε)
  linarith

end
end SlabHeat3D
