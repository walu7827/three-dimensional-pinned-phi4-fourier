import SlabHeat3D.DelayedExit
import SlabHeat3D.ExitBath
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

/-- The same homogeneous characteristic as in the bulk Volterra integral,
now ending at the outgoing face at observation time q.1. -/
def exitSource (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (q : ℝ × SlabWave) (b : ℝ) :=
  let a := max ((q.1-b)/ℓ) 0
  (rayEnergy ν false a (exitPoint q.2):ℂ) * F (b,slabRay ν false a (exitPoint q.2))

def drivenExit (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (q : ℝ × SlabWave) :=
  freeExit ν ℓ q - ∫ b in Ioo 0 q.1,exitSource ν ℓ F q b

private theorem prior_times {t : ℝ} (ht : t≤T) : Ioc 0 T ∩ Iio t=Ioo 0 t := by
  ext b
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.le.trans ht⟩,e.2⟩⟩

private theorem delayed_indicator (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (q : ℝ × SlabWave) :
    (fun b => delayedFlux ν ℓ F b q)=
      (Iio q.1).indicator (fun b => exitFactor ν q.2*exitSource ν ℓ F q b) := by
  funext b
  by_cases h : b<q.1 <;> simp [delayedFlux,h,exitFlux,exitSource]

theorem driven_density (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (q : ℝ × SlabWave) (ht : q.1≤T) :
    bathDensity ν (drivenExit ν ℓ F) q=bathDensity ν (freeExit ν ℓ) q+
      ∫ b in Ioc 0 T,delayedFlux ν ℓ F b q := by
  rw [delayed_indicator,setIntegral_indicator measurableSet_Iio,prior_times ht,integral_const_mul]
  unfold bathDensity drivenExit
  ring

/-- The unweighted Duhamel trace is integrable in source time almost
everywhere on the outgoing time-wave space. Grazing waves have zero measure. -/
theorem driven_exit_integrable (p : 0<ν) (hl : 0<ℓ) {S : ℝ} (ht : T≤S)
    {h : ParityTimeSpace S} {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p h F) :
    ∀ᵐ q ∂V(T),IntegrableOn (exitSource ν ℓ F q) (Ioo 0 q.1) := by
  filter_upwards [(delayed_flux_read p hl ht e).1.prod_left_ae,
    Measure.quasiMeasurePreserving_snd.ae exit_wave_regular,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with q i hk u
  have v : 0<exitSpeed ν q.2 := normal_travel_pos (limit_mass_positive p _ _) hk
  have r : exitReflection ν q.2<1 := wall_reflectivity_lt_one (limit_mass_positive p _ _) hk
  have z : exitFactor ν q.2≠0 := by
    unfold exitFactor
    apply mul_ne_zero
    · unfold impactSign
      split <;> norm_num
    · exact_mod_cast (div_pos (mul_pos v (sub_pos.mpr r)) (by norm_num : (0:ℝ)<2)).ne'
  change Integrable (fun b => delayedFlux ν ℓ F b q) W(T) at i
  rw [delayed_indicator,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,prior_times u.2] at i
  exact (i.const_mul (exitFactor ν q.2)⁻¹).congr
    (ae_of_all _ fun b => inv_mul_cancel_left₀ z _)

end
end SlabHeat3D
