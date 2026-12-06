import SlabHeat3D.WickMeanGram
import SlabHeat3D.FullTripleIntegral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U


variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "w" => fun _ : ℝ => (R:ℂ)⁻¹

theorem mean_weight (R : ℝ) : MemLp (fun _ : ℝ => (R:ℂ)⁻¹) 2
    (volume.restrict (Icc (0:ℝ) R)) := memLp_const _

theorem mean_weight_square (hR : 0<R) :
    (∫ _ : ℝ,‖(R:ℂ)⁻¹‖^2 ∂μ)=1/R := by
  simp [Measure.real,Real.volume_Icc,hR.le,abs_of_pos hR]
  field_simp

theorem mean_layer_apply (D : Root) (hR : 0<R) (K : ComplexSlots J k) (a : Fin k → J) :
    layerIntegral D R (w) K a=timeMean R (fun t => propagateSlots D t K a) := by
  rw [layer_apply D (mean_weight R),integral_const_mul,integral_Icc_eq_integral_Ioc,
    timeMean,intervalIntegral.integral_of_le hR.le,div_eq_inv_mul]

theorem harmonic_tensor_mean (hR : 0<R) (K : ComplexSlots J k) :
    harmonicMean U R (energyAppellTensor U H K)=
      energyAppellTensor U H (layerIntegral U R (w) K) := by
  funext x
  unfold harmonicMean
  refine (timeMean_congr hR.le (g:=fun t => energyAppellTensor U H
    (propagateSlots U t K) x) (fun t ht => congrFun
      (harmonic_wick_transition hν zero_le_one he hs ht K) x)).trans ?_
  simp only [energyAppellTensor,mean_layer_apply U hR,mul_comm (energyAppell U H _ x:ℂ)]
  exact timeMean_sum R _ (propagate_continuous U K) _

/-- R14 §2. The stationary projection estimate acts on ordered slots.
Only the final Wick read pays the factorial for symmetrization. -/
theorem triple_mean_power (hR : 0<R) {D C : ℝ} (hd : 0≤D)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤D*(1+t)^(-((7:ℝ)/6)))
    (T : S → ComplexSlots J k) (mass : (∑ i,cMass (T i))≤C*slabVolume n M) :
    slabPower H (harmonicMean U R (energyAppellTensor U H (newTriple U T)))≤
      ((k+3).factorial:ℝ)*(12*(D*(1/ν^2)^2))*C/R := by
  have e := full_triple_square hν zero_le_one he hs hR hd decay (mean_weight R) T
  rw [mean_weight_square hR] at e
  have v := slab_volume_pos (n:=n) (M:=M)
  rw [harmonic_tensor_mean hν he hs hR]
  apply (ordered_wick_power hν he hs _).trans
  have u := e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left mass (by positivity : 0≤1/R)) (by positivity))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by positivity : 0≤((k+3).factorial:ℝ))) v.le).trans
  exact le_of_eq (by field_simp)

end
end SlabHeat3D.EulerSum
