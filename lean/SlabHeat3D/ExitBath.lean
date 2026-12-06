import SlabHeat3D.ReflectedBathGreen
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

local notation "V(" t ")" => Measure.prod W(t) waveLaw

/-- The free outgoing value is evaluated by tracing the nonhomogeneous
boundary injection backwards. No evaluation of an L² class on a face. -/
def freeExit (ν ℓ : ℝ) (q : ℝ × SlabWave) :=
  zeroCollisionStep ν ℓ (ℓ*(exitPoint q.2).1) q.1 q.2

def bathDensity (ν : ℝ) (g : ℝ × SlabWave → ℂ) (q : ℝ × SlabWave) :=
  exitFactor ν q.2 * (impactSign (exitSide q.2)/2-g q)

/-- R1 time-averaged bath reading with the original signed outgoing weight. -/
def bathAverage (ν : ℝ) (g : ℝ × SlabWave → ℂ) (t : ℝ) :=
  (∫ s in Ioc 0 t,∫ w,bathDensity ν g (s,w) ∂waveLaw)/(t:ℂ)

private theorem speed_le (p : 0<ν) (w : SlabWave) : exitSpeed ν w≤1/ν := by
  have h (u : WaveCircle) : (fourier 1 u).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have m := limit_mass_positive p w.2.1 w.2.2
  have t : ν≤bandFrequency (limitingNormalMass ν w.2.1 w.2.2) (normalAngle w.1) := by
    apply le_of_sq_le_sq _ (band_frequency_pos m _).le
    rw [band_frequency_sq m,limitingNormalMass]
    linarith [h w.2.1,h w.2.2,Real.cos_le_one (normalAngle w.1)]
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) p t

private theorem sign_norm (s : Bool) : ‖impactSign s‖=1 := by cases s <;> simp [impactSign]

theorem free_bath_integrable (p : 0<ν) (ℓ T : ℝ) :
    Integrable (bathDensity ν (freeExit ν ℓ)) V(T) := by
  have m : Measurable (freeExit ν ℓ) :=
    (zero_collision_meas p ℓ).comp
      (measurable_fst.prodMk (exit_point_meas.comp measurable_snd))
  have a : Measurable (bathDensity ν (freeExit ν ℓ)) :=
    ((exit_factor_meas ν).comp measurable_snd).mul
      (((((measurable_of_finite impactSign).comp exit_side_meas).comp measurable_snd).div_const 2).sub m)
  apply (integrable_const (1/ν)).mono' a.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae exit_wave_regular] with q hk
  have u : 0<exitSpeed ν q.2 := normal_travel_pos (limit_mass_positive p _ _) hk
  have l : 0≤exitReflection ν q.2 := wall_reflectivity_nonneg _ _
  have r : exitReflection ν q.2<1 := wall_reflectivity_lt_one (limit_mass_positive p _ _) hk
  have b : ‖freeExit ν ℓ q‖≤1/2 := zero_collision_bound p ℓ (q.1,exitPoint q.2)
  rw [bathDensity,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_sub_le _ _).trans ?_)).trans ?_
  · rw [norm_div,sign_norm,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    linarith
  · rw [exitFactor,norm_mul,sign_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by have := sub_pos.mpr r; positivity)]
    exact le_trans (by nlinarith : exitSpeed ν q.2*(1-exitReflection ν q.2)/2≤exitSpeed ν q.2)
      (speed_le p _)

end
end SlabHeat3D
