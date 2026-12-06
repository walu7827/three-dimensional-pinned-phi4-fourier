import SlabHeat3D.ShortAverageRate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U


variable {ι : Type*} [Fintype ι]

theorem harmonic_square_integrable {f : Ph → ℂ} (h : TG f) :
    Integrable (fun x => ‖f x‖^2) H := by
  have m : Integrable (fun x => conj (f x)*f x) H :=
    fourth_complex_integrable hν he hs
      ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp h).mul h)
  simp_rw [Complex.conj_mul',←Complex.ofReal_pow] at m
  simpa only [Complex.ofReal_re] using m.re

theorem finite_mean_power (f : ι → Ph → ℂ) (h : ∀ i,TG (f i)) :
    slabPower H (fun x => ∑ i,f i x)≤(Fintype.card ι:ℝ)*∑ i,slabPower H (f i) := by
  have b := harmonic_square_integrable hν he hs
    (show TG (fun x => ∑ i,f i x) from Function.HasTemperateGrowth.sum (fun i _ => h i))
  have m := fun i => harmonic_square_integrable hν he hs (h i)
  unfold slabPower
  rw [←sum_div,←mul_div_assoc,←integral_finset_sum _ (fun i _ => m i),←integral_const_mul]
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  apply integral_mono b ((integrable_finset_sum _ (fun i _ => m i)).const_mul _)
  intro x
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖f i x‖)

theorem mean_diagram_sum (a : ι → DiagramShape) (X : ∀ i,(a i).Input n M)
    {R : ℝ} (hR : 0≤R) :
    harmonicMean U R (diagramSum a X U)=fun x => ∑ i,harmonicMean U R ((X i).test U) x := by
  funext x
  have m (i) : IntervalIntegrable (fun t => harmonicTransition U t ((X i).test U) x)
      volume 0 R := by
    rw [diagram_inverse_chart hν he hs]
    let K := ((X i).right (complexChart U⁻¹)).tensor
    have p : Continuous (fun t => energyAppellTensor U H (propagateSlots U t K) x) :=
      continuous_finset_sum _ (fun a _ => continuous_const.mul (propagate_continuous U K a))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact p.continuousOn.congr fun t ht => congrFun
      (harmonic_wick_transition hν zero_le_one he hs ht.1 K) x
  refine (timeMean_congr hR (fun t ht => congrFun (sum_transition hν he hs a X ht) x)).trans ?_
  unfold harmonicMean timeMean
  rw [intervalIntegral.integral_finset_sum (f:=fun i t => harmonicTransition U t ((X i).test U) x)
    (fun i _ => m i),sum_div]

end
end SlabHeat3D.EulerSum
