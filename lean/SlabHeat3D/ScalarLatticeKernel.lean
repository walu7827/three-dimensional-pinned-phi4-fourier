import SlabHeat3D.AmplitudeRemoval
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- m is the full squared pinning, including the periodic Hartree shift. -/
def latticeEnergy (m : ℝ) (z : RealTriple) :=
  m+6-2*Real.cos z.1-2*Real.cos z.2.1-2*Real.cos z.2.2

def latticePhase (m s t : ℝ) (z : RealTriple) :=
  Complex.exp (((s*Real.sqrt (latticeEnergy m z)*t:ℝ):ℂ)*I)

def scalarKernel (m s t : ℝ) (k : FrequencyTriple) :=
  tripleAverage (fun z => character3 k z*latticePhase m s t z)

theorem lattice_energy_pos {m : ℝ} (mp : 0<m) (z : RealTriple) : 0<latticeEnergy m z := by
  unfold latticeEnergy
  linarith only [mp,Real.cos_le_one z.1,Real.cos_le_one z.2.1,Real.cos_le_one z.2.2]

theorem continuous_lattice_phase (m s t : ℝ) : Continuous (latticePhase m s t) := by
  unfold latticePhase latticeEnergy; fun_prop

theorem lattice_phase_norm (m s t : ℝ) (z : RealTriple) : ‖latticePhase m s t z‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem real_energy_root {m : ℝ} (mp : 0<m) (z : RealTriple) :
    (angleEnergy m z.1 z.2.1 z.2.2)^((1:ℂ)/2)=(Real.sqrt (latticeEnergy m z):ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (lattice_energy_pos mp z).le]
  unfold latticeEnergy angleEnergy
  push_cast; rfl

theorem scalar_kernel_unit_bound (m s t : ℝ) (k : FrequencyTriple) : ‖scalarKernel m s t k‖≤1 := by
  apply angle_mean_bound (by ring)
  intro θ
  apply angle_mean_bound (by ring)
  intro y
  apply angle_mean_bound (by ring)
  intro x
  rw [norm_mul,character3_norm,lattice_phase_norm,one_mul]

variable {n : ℕ}

/-- The two transverse frequencies have opposite sign to the image
indices. The normal frequency contains the entire path length. -/
theorem weighted_image_identity (V : ℕ → ℂ) {m : ℝ} (mp : 0<m) (s t : ℝ)
    (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (l h : ℤ) :
    continuousImage (fun θ => planeWave V m s t i j p a c θ) l h=
      tripleAverage (fun z => character3 ((pathLength i j p a c:ℤ),-l,-h) z*
        latticePhase m s t z*realTrace (angularAmplitude V m s i j p a c) z) := by
  rw [image_as_average]
  congr 1; funext z
  have e : Complex.exp (I*((pathLength i j p a c:ℂ)*z.1+
      (s:ℂ)*(angleEnergy m z.1 z.2.1 z.2.2)^((1:ℂ)/2)*t))=
      harmonic (pathLength i j p a c) z.1*latticePhase m s t z := by
    rw [real_energy_root mp z,harmonic,latticePhase,←Complex.exp_add]
    congr 1; push_cast; ring
  simp only [planeWave,e,character3,realTrace]
  ring

theorem scalar_kernel_transfer {r K D m : ℝ} (rp : 0<r) (kp : 0≤K) (dp : 0≤D) (mp : 0<m)
    (V : ℕ → ℂ) (s t : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (hf : TripleStrip r K (angularAmplitude V m s i j p a c))
    (bare : ∀ k,‖scalarKernel m s t k‖≤D) (l h : ℤ) :
    ‖continuousImage (fun θ => planeWave V m s t i j p a c θ) l h‖≤K*spectralMass r^3*D := by
  rw [weighted_image_identity V mp]
  exact remove_periodic_amplitude rp kp dp hf (continuous_lattice_phase m s t) (lattice_phase_norm m s t) bare _

end
end SlabHeat3D
