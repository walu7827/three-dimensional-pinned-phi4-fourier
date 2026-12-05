import SlabHeat3D.FlightLift
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
local notation "hg" => (by norm_num : (0:ℝ)≤1)

def limitingNormalMass (ν : ℝ) (y z : WaveCircle) :=
  ν^2+0+(4-2*(fourier 1 y).re-2*(fourier 1 z).re)

omit [NeZero M] in
private theorem grid_cos (p : ZMod M) :
    Real.cos (transverseFrequency p)=(fourier 1 (gridAngle p)).re := by
  have e : gridAngle p=((transverseFrequency p:ℝ):WaveCircle) := by
    unfold gridAngle unitAngle transverseFrequency
    rw [mul_div_assoc]
  have a := normal_carrier (n:=1) (Fin.last 1) (transverseFrequency p)
  simp only [Fin.val_last,Nat.cast_one,one_mul] at a
  rw [e,a,Complex.exp_ofReal_mul_I_re]

variable {ν : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ i,NeZero (m i)] {ε : ℕ → ℝ}
    (he : ∀ i,0≤ε i) (hs : ∀ i,3*ε i<ν^4) (hz : Tendsto ε atTop (𝓝 0))
    {p : ∀ i,Face (m i)} {y z : WaveCircle}
    (hy : Tendsto (fun i => gridAngle (p i).1) atTop (𝓝 y))
    (hw : Tendsto (fun i => gridAngle (p i).2) atTop (𝓝 z))

include hz hy hw in
theorem flight_mass_limit :
    Tendsto (fun i => slabBulkMass hν (he i) (hs i) i (m i) (p i)) atTop
      (𝓝 (limitingNormalMass ν y z)) := by
  let c := fun i => periodicHartreeValue hν hg (he i) i (m i) (hs i)
  have h (i : ℕ) := physical_periodic_hartree_value hν hg (he i) i (m i) (hs i)
  have a : Tendsto (fun i => 3*ε i*c i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => mul_nonneg (mul_nonneg (by norm_num) (he i)) (h i).1.le)
      (fun i => mul_le_mul_of_nonneg_left (h i).2.1 (mul_nonneg (by norm_num) (he i))) ?_
    simpa only [mul_zero,zero_mul] using (hz.const_mul 3).mul_const (1/ν^2)
  have f : Continuous (fun u : WaveCircle => (fourier 1 u).re) :=
    Complex.continuous_re.comp (fourier 1).continuous
  simp only [slabBulkMass,normalBackground,grid_cos,limitingNormalMass]
  exact (tendsto_const_nhds.add a).add ((tendsto_const_nhds.sub
    (((f.tendsto y).comp hy).const_mul 2)).sub (((f.tendsto z).comp hw).const_mul 2))

include hz hy hw in
/-- R6 (46). Keep the moving Hartree mass inside the amplitude up to
the limit. The product of j reflections gives the energy weight in (50). -/
theorem physical_reflection_limit (s : Bool) {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    wallReflectivity (limitingNormalMass ν y z) k<1 ∧
    Tendsto (fun i => ‖wallAmplitude (slabBulkMass hν (he i) (hs i) i (m i) (p i))
      s (firstWall s k) k^j‖^2) atTop (𝓝 (wallReflectivity (limitingNormalMass ν y z) k^j)) := by
  have a := flight_mass_limit hν he hs hz hy hw
  have d : 0<limitingNormalMass ν y z := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' a fun i => (physical_background_interval (n:=i) hν (he i) le_rfl (hs i) (p i)).1)
  refine ⟨wall_reflectivity_lt_one d hk,?_⟩
  have c : ContinuousAt (fun x => wallAmplitude x s (firstWall s k) k) (limitingNormalMass ν y z) := by
    have b (v : Bool) : Continuous (fun x => wallFactor x s v k) := by
      unfold wallFactor flightRate bandFrequency
      fun_prop
    exact (b _).continuousAt.neg.div (b _).continuousAt (wall_factor_ne d _ _ _)
  rw [←wall_amplitude_power _ s k, pow_right_comm,←norm_pow]
  exact ((c.tendsto.comp a).pow j).norm.pow 2

end
end SlabHeat3D
