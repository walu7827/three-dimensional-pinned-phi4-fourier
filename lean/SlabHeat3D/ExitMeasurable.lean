import SlabHeat3D.ExitFlux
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

private theorem angle_meas : Measurable normalAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable

private theorem mass_meas (ν : ℝ) :
    Measurable (fun w : SlabWave => limitingNormalMass ν w.2.1 w.2.2) := by
  unfold limitingNormalMass
  fun_prop

theorem exit_side_meas : Measurable exitSide := by
  have a : Measurable (firstWall true) := by
    have e : firstWall true=(fun k => if 0<waveSign true*Real.sin k then true else false) := by
      funext k
      simp [firstWall]
    rw [e]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul Real.measurable_sin))
      measurable_const measurable_const
  exact a.comp (angle_meas.comp measurable_fst)

theorem exit_point_meas : Measurable exitPoint :=
  (Measurable.ite (measurableSet_eq_fun exit_side_meas measurable_const)
    measurable_const measurable_const).prodMk measurable_id

theorem exit_speed_meas (ν : ℝ) : Measurable (exitSpeed ν) := by
  have a := angle_meas
  have b := mass_meas ν
  unfold exitSpeed normalTravel bandFrequency
  fun_prop

theorem exit_reflection_meas (ν : ℝ) : Measurable (exitReflection ν) := by
  have a := angle_meas
  have b := mass_meas ν
  unfold exitReflection wallReflectivity bandFrequency
  fun_prop

theorem exit_factor_meas (ν : ℝ) : Measurable (exitFactor ν) :=
  ((measurable_of_finite impactSign).comp exit_side_meas).mul
    ((((exit_speed_meas ν).mul (measurable_const.sub (exit_reflection_meas ν))).div
      measurable_const).complex_ofReal)

theorem exit_leg_meas (ν ℓ : ℝ) (j : ℕ) : MeasurableSet (exitLeg ν ℓ j) :=
  measurableSet_eq_fun (ray_count_meas ν false (measurable_fst.div_const ℓ)
    (exit_point_meas.comp measurable_snd)) measurable_const

theorem exit_flux_meas (ν ℓ : ℝ) {f : PacketPoint → ℂ} (m : Measurable f) :
    Measurable (exitFlux ν ℓ f) := by
  have t : Measurable (fun q : ℝ × SlabWave => max (q.1/ℓ) 0) :=
    (measurable_fst.div_const ℓ).max measurable_const
  have x : Measurable (fun q : ℝ × SlabWave => exitPoint q.2) :=
    exit_point_meas.comp measurable_snd
  exact ((exit_factor_meas ν).comp measurable_snd).mul
    ((ray_energy_meas ν false t x).complex_ofReal.mul (m.comp (slab_ray_meas ν false t x)))

theorem cell_hit_meas (ν ℓ T : ℝ) (j : ℕ) {f : PacketPoint → ℂ} (m : Measurable f) :
    Measurable (cellHit ν ℓ T j f) := by
  have a : Measurable (fun w => impactSign (imageWall (exitSide w) j)) :=
    (measurable_of_finite (fun b => impactSign (imageWall b j))).comp exit_side_meas
  have b : Measurable (fun q : PacketPoint => firstSpan (exitSide q.2) q.1) :=
    Measurable.ite (measurableSet_eq_fun (exit_side_meas.comp measurable_snd) measurable_const)
      (measurable_const.sub measurable_fst) measurable_fst
  have c : Measurable (exitClock ν ℓ j) :=
    measurable_const.mul ((b.add measurable_const).div ((exit_speed_meas ν).comp measurable_snd))
  have r := exit_reflection_meas ν
  have k : Measurable (fun w => ((1-exitReflection ν w)*exitReflection ν w^j/2:ℝ)) := by fun_prop
  exact (((a.mul k.complex_ofReal).comp measurable_snd).mul
    (hit_by_measurable.comp (c.prodMk measurable_const))).mul m

end
end SlabHeat3D
