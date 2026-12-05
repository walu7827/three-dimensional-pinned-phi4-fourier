import SlabHeat3D.FourPolarProduct
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

@[fun_prop] theorem closed_wave_cont (i : Fin 4) :
    Continuous (fun k => closedWaves k i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd
  · exact last_wave_cont

theorem normal_wave_regular : ∀ᵐ w ∂waveHaar,(fourier 1 w).im≠0 := by
  have p : MeasurePreserving Prod.fst frameLaw waveHaar := measurePreserving_fst
  have c : Continuous (fun w : WaveCircle => (fourier 1 w).im) := Complex.continuous_im.comp (fourier 1).continuous
  have m : MeasurableSet {w : WaveCircle | (fourier 1 w).im≠0} :=
    (isOpen_ne_fun c continuous_const).measurableSet
  rw [←p.map_eq,ae_map_iff p.measurable.aemeasurable m]
  filter_upwards [frame_nongrazing] with t h
  obtain ⟨k,e,hk⟩ := h
  have a := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at a
  rw [←e,a,Complex.exp_ofReal_mul_I_im]
  exact hk

theorem closed_impact_measurable {ν : ℝ} (p : 0<ν) (ℓ l q X : ℝ) (i : Fin 4) (s : Bool) :
    AEStronglyMeasurable (fun k => faceImpactSymbol ν ℓ l q (X,closedWaves k i) s) freeLaw := by
  let f := fun k => faceImpactSymbol ν ℓ l q (X,closedWaves k i) s
  have v : ∀ᵐ w ∂waveLaw,(fourier 1 w.1).im≠0 :=
    Measure.quasiMeasurePreserving_fst.ae normal_wave_regular
  have h : ∀ᵐ k ∂freeLaw,ContinuousAt f k := by
    filter_upwards [closed_ae v] with k hk
    exact (face_impact_cont_at p ℓ l q s (x:=(X,closedWaves k i)) (hk i)).comp
      (f:=fun z => (X,closedWaves z i)) (continuous_const.prodMk (closed_wave_cont i)).continuousAt
  have a : ContinuousOn f {k | ContinuousAt f k} := fun _ t => t.continuousWithinAt
  have b := a.aestronglyMeasurable (μ:=freeLaw) (measurableSet_of_continuousAt f)
  rw [Measure.restrict_eq_self_of_ae_mem (s:={k | ContinuousAt f k}) h] at b
  exact b

@[fun_prop] theorem closed_frequency_cont (ν X : ℝ) (i : Fin 4) :
    Continuous (fun k => bareFrequency ν (X,closedWaves k i)) :=
  (dispersion_cont ν).comp (continuous_const.prodMk (closed_wave_cont i))

theorem wave_phase_cont (ν X : ℝ) (s : FourSigns) : Continuous (fun k => wavePhase ν X k s) := by
  unfold wavePhase
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (closed_frequency_cont ν X i)

theorem inverse_denominator_cont {ν : ℝ} (p : 0<ν) (X : ℝ) :
    Continuous (fun k => (waveDenominator ν X k)⁻¹) := by
  apply Continuous.inv₀
  · exact continuous_finset_prod _ fun i _ =>
      (Complex.continuous_ofReal.comp (closed_frequency_cont ν X i)).pow 2
  · intro k
    apply prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ (by exact_mod_cast (bare_frequency_pos p (X,closedWaves k i)).ne')

end
end SlabHeat3D
