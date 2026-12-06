import SlabHeat3D.AngularDispersionHessian
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Dispersion

private theorem ray_along (x v : RealTriple) :
    Along (fun r : ℝ => x+r • v) v 0 := by
  have a (y d : ℝ) : HasDerivAt (fun r : ℝ => y+r*d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add y
  exact ⟨a _ _,a _ _,a _ _⟩

private theorem ray_deriv (x v : RealTriple) :
    HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

private theorem wave_first {m : ℝ} (p : 0<m) (x v : RealTriple) :
    fderiv ℝ (wave m) x v=slope m x v := by
  have d := (angular_wave_analytic p).differentiable (by simp)
  have h := (d _).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv x v)
  simpa only [zero_smul,add_zero] using h.unique (wave_along p (ray_along x v))

/-- Identify the actual second Fréchet derivative with the R4 mixed derivative. -/
theorem wave_second {m : ℝ} (p : 0<m) (x u v : RealTriple) :
    fderiv ℝ (fderiv ℝ (wave m)) x u v=second m x u v := by
  have d : ContDiff ℝ ⊤ (fderiv ℝ (wave m)) :=
    (angular_wave_analytic p).fderiv_right le_top
  have h := (((d.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (ray_deriv x u)).clm_apply (hasDerivAt_const 0 v))
  simp only [Function.comp_apply,zero_smul,add_zero,map_zero] at h
  simp only [wave_first p] at h
  have t := mixed_along p (ray_along x u) 0 v
  simp only [first,dot3,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_zero,zero_smul] at t
  exact h.unique t

theorem dispersion_det_origin {ν : ℝ} (p : 0<ν) :
    (dispersionHessian ν 0).det=(ν⁻¹)^3 := by
  have h : torusAngles 0=0 := by simp [torusAngles]
  have v : wave (ν^2) 0=ν := by
    rw [wave,show latticeEnergy (ν^2) 0=ν^2 by simp [latticeEnergy]; ring,Real.sqrt_sq p.le]
  rw [←h,Matrix.det_fin_three]
  simp [dispersion_angle_hessian,wave_second (sq_pos_of_pos p),second,v,Dispersion.slope,
    bend,dot3,sine,waveDirection]
  ring

end
end SlabHeat3D
