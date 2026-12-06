import SlabHeat3D.Loss208Measure
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)

open Dispersion
open private wave_first from SlabHeat3D.DispersionDetOrigin

private def speed208 (ν : ℝ) (a : SlabWave) :=
  fderiv ℝ (legChart ν a) 0 (1,0,0)

include p in
private theorem speed_angle208 (z : RealTriple) :
    speed208 ν (torusAngles z)=Real.sin z.1/wave (ν^2) z := by
  have e : legChart ν (torusAngles z)=fun x => wave (ν^2) (z+x) := by
    funext x
    rw [←dispersion_angle]
    simp [legChart,torusAngles]
  rw [speed208,e,fderiv_comp_add_left,add_zero,wave_first (sq_pos_of_pos p)]
  simp [Dispersion.slope,dot3,sine]

include p in
private theorem speed_other208 (a : SlabWave) : ∃ b,speed208 ν b≠speed208 ν a := by
  have z : speed208 ν (torusAngles 0)=0 := by rw [speed_angle208 p]; simp
  have q : 0<speed208 ν (torusAngles (π/2,0,0)) := by
    rw [speed_angle208 p]
    exact div_pos (by simp) (wave_pos (sq_pos_of_pos p) _)
  by_cases h : speed208 ν a=0
  · exact ⟨_,q.ne'.trans_eq h.symm⟩
  · exact ⟨_,z.trans_ne (Ne.symm h)⟩

include p in
private theorem exchange_deriv208 (a b : SlabWave) :
    fderiv ℝ (collisionChart ν (a,b,a)) 0 (0,0,(1,0,0))=speed208 ν b-speed208 ν a := by
  have h (x) (A : WaveOffsets →L[ℝ] RealTriple) :=
    (((leg_chart_smooth p x).differentiable (by simp) _).hasFDerivAt.comp 0 A.hasFDerivAt)
  have d := (((h a offsetA).add (h b offsetB)).sub (h a offsetC)).sub (h b offsetD)
  rw [collision_chart_eq]
  dsimp only
  rw [show a+b-a=b by abel,d.fderiv]
  simp only [map_zero,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,offsetD]
  change fderiv ℝ (legChart ν a) 0 0+fderiv ℝ (legChart ν b) 0 0-
    speed208 ν a-fderiv ℝ (legChart ν b) 0 ((0:RealTriple)+0-(1,0,0))=_
  rw [map_zero,map_zero,zero_add,zero_sub,zero_add,zero_sub,map_neg]
  unfold speed208
  ring

include p in
/-- At every outer wave an exchange resonance has a nonzero internal
angular partial. Differentiating the third leg also moves the fourth. -/
theorem exchange208 (a : SlabWave) :
    ∃ b,collisionPhase ν (a,b,a)=0 ∧
      fderiv ℝ (collisionChart ν (a,b,a)) 0 (0,0,(1,0,0))≠0 := by
  obtain ⟨b,h⟩ := speed_other208 p a
  refine ⟨b,?_,by rw [exchange_deriv208 p]; exact sub_ne_zero.mpr h⟩
  rw [phase_four]
  dsimp only
  rw [show a+b-a=b by abel]
  ring

end
end SlabHeat3D.EulerSum
