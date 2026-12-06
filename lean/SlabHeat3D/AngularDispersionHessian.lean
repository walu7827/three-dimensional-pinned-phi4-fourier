import SlabHeat3D.AnalyticWaveNull
import SlabHeat3D.PhaseDifferential
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Dispersion

def waveDirection : Fin 3 → RealTriple := ![(1,0,0),(0,1,0),(0,0,1)]

/-- Angular Hessian of the actual pinned frequency in the translated torus chart. -/
def dispersionHessian (ν : ℝ) (k : SlabWave) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ (fun z => bareFrequency ν (0,k+torusAngles z))) 0
    (waveDirection i) (waveDirection j)

private theorem cos_angle (x : ℝ) : (fourier 1 (x:WaveCircle)).re=Real.cos x := by
  have h : fourier 1 (x:WaveCircle)=Complex.exp ((x:ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [h,Complex.exp_ofReal_mul_I_re]

theorem dispersion_angle (ν : ℝ) (z : RealTriple) :
    bareFrequency ν (0,torusAngles z)=wave (ν^2) z := by
  simp only [bareFrequency,limitingNormalMass,torusAngles,cos_angle,wave,latticeEnergy]
  congr 1
  ring

theorem dispersion_angle_hessian (ν : ℝ) (z : RealTriple) (i j : Fin 3) :
    dispersionHessian ν (torusAngles z) i j=
      fderiv ℝ (fderiv ℝ (wave (ν^2))) z (waveDirection i) (waveDirection j) := by
  have e : (fun x => bareFrequency ν (0,torusAngles z+torusAngles x))=
      (fun x => wave (ν^2) (z+x)) := by
    funext x
    rw [←dispersion_angle]
    simp [torusAngles]
  unfold dispersionHessian
  rw [e]
  simp_rw [show fderiv ℝ (fun x => wave (ν^2) (z+x))=
    (fun x => fderiv ℝ (wave (ν^2)) (z+x)) from funext (fun _ => fderiv_comp_add_left z),
    fderiv_comp_add_left,add_zero]

theorem angular_wave_analytic {m : ℝ} (p : 0<m) : ContDiff ℝ ⊤ (wave m) := by
  exact (show ContDiff ℝ ⊤ (latticeEnergy m) by unfold latticeEnergy; fun_prop).sqrt
    (fun z => (lattice_energy_pos p z).ne')

theorem angular_det_analytic {ν : ℝ} (p : 0<ν) :
    ContDiff ℝ ⊤ (fun z => (dispersionHessian ν (torusAngles z)).det) := by
  have h (i j : Fin 3) :
      ContDiff ℝ ⊤ (fun z => dispersionHessian ν (torusAngles z) i j) := by
    simp_rw [dispersion_angle_hessian]
    have a : ContDiff ℝ ⊤ (fderiv ℝ (wave (ν^2))) :=
      (angular_wave_analytic (sq_pos_of_pos p)).fderiv_right le_top
    have b : ContDiff ℝ ⊤ (fderiv ℝ (fderiv ℝ (wave (ν^2)))) :=
      a.fderiv_right le_top
    exact (b.clm_apply contDiff_const).clm_apply contDiff_const
  simp_rw [Matrix.det_fin_three]
  repeat' first | apply ContDiff.sub | apply ContDiff.add | apply ContDiff.mul | exact h _ _

end
end SlabHeat3D
