import SlabHeat3D.Crossing233Trace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

theorem continuous_harmonic233 (V : Mat) : Continuous (harmonicCorr233 V) := by
  simp_rw [funext (harmonic_face233 V)]
  apply continuous_const.mul
  refine continuous_finset_sum _ fun o _ => continuous_const.mul ?_
  simp only [faceTimeHessian,signed_ports_pair,fullFaceTrace]
  refine continuous_finset_sum _ fun b _ => ?_
  exact ((Complex.continuous_ofReal.comp (coefficient_cont V _ _)).mul continuous_const).mul
    (Complex.continuous_ofReal.comp (coefficient_cont V _ _))

theorem continuous_tent233 {k : ℝ → ℂ} (c : Continuous k) :
    ContinuousOn (tentReading k) (Ioi 0) := by
  have d : Continuous (fun x : ℝ => (x:ℂ)*k x) := Complex.continuous_ofReal.mul c
  have v := intervalIntegral.continuous_primitive (μ:=volume) (fun a b => c.intervalIntegrable a b) 0
  have w := intervalIntegral.continuous_primitive (μ:=volume) (fun a b => d.intervalIntegrable a b) 0
  refine (v.continuousOn.sub (w.continuousOn.div Complex.continuous_ofReal.continuousOn
    (fun t ht => Complex.ofReal_ne_zero.mpr (show 0<t from ht).ne'))).congr ?_
  intro t _
  simp only [Pi.div_apply]
  rw [tentReading,←intervalIntegral.integral_div,
    ←intervalIntegral.integral_sub (c.intervalIntegrable _ _) ((d.intervalIntegrable _ _).div_const _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
  ring

include hn in
/-- R1 (1), with both equilibrium laws. The difference of the tent
readings has the opposite sign to the difference of the fluxes. -/
theorem tent_gap233 {T : ℝ} (ht : 0<T) :
    tentReading (faceCorrelationGap W ν ε) T =
      harmonicFlux233 W T-(flux233 n M ν ε T:ℂ) := by
  let f := fun t => (sourceCorrelation n M ν 1 ε t:ℂ)/(area M:ℂ)
  have c : ContinuousOn f (Ici 0) := by
    apply ((face_gap_continuous (M:=M) p a s hn).add (continuous_harmonic233 W).continuousOn).congr
    intro t ht
    rw [Pi.add_apply,gap_eq233 p a s hn (show 0≤t from ht),sub_add_cancel]
  let k := fun u : ℝ => ((1-u/T:ℝ):ℂ)
  have ck : Continuous k := by unfold k; fun_prop
  have i : IntervalIntegrable (fun t => k t*f t) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact ck.continuousOn.mul (c.mono Icc_subset_Ici_self)
  have j : IntervalIntegrable (fun t => k t*harmonicCorr233 W t) volume 0 T := (ck.mul (continuous_harmonic233 W)).intervalIntegrable (μ:=volume) 0 T
  have e : tentReading (faceCorrelationGap W ν ε) T =
      tentReading f T-tentReading (harmonicCorr233 W) T := by
    unfold tentReading
    dsimp only [k] at i j
    rw [←intervalIntegral.integral_sub i j]
    apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le ht.le] at h
    dsimp only
    rw [gap_eq233 p a s hn h.1,mul_sub]
  have l : tentReading f T =
      (((1/area M)*∫ u in (0:ℝ)..T,(1-u/T)*sourceCorrelation n M ν 1 ε u:ℝ):ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      ←intervalIntegral.integral_ofReal,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f,Complex.ofReal_mul]
    ring
  rw [e,l,flux233_corr p a hn ht,harmonicFlux233,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end
end SlabHeat3D
