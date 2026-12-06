import SlabHeat3D.MixedTripleSignal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "Vol" => slabVolume n M
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

variable (e : Site n M ≃ Site n M) (y : Site n M → Site n M) (c : Bool)
local notation "A₀" => lagRow44 U false ∘ e
local notation "Y₀" => lagRow44 U c ∘ y
variable {C : ℝ}
local notation "cost" => 26*(mixedCost44 ν C*(1/ν^2)^2)

def mixedSlots (A Y : S → J → ℝ) (T : S → ComplexSlots J k) :=
  ∑ i,attachLeg (A i) (attachLeg (A i) (attachLeg (Y i) (T i)))

theorem mixed_layer_identity (B : Root) (A Y : S → J → ℝ) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (T : S → ComplexSlots J k) :
    cMass (layerIntegral B R w (mixedSlots A Y T))=
      ∑ v,cMass (fun x => ∫ t,mixedSignal (mixedFeature B A Y) (tripleTail B w T v) x t ∂μ) := by
  rw [full_three_mass]
  apply sum_congr rfl
  intro v _
  congr 1
  funext x
  rw [layer_apply B hw]
  apply integral_congr_ae
  filter_upwards with t
  simp only [mixedSlots,propagate_sum,propagate_attach,sum_apply,attachLeg,slot_head_cons,
    slot_tail_cons,mul_sum,mixedSignal,mixedFeature,tripleTail,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem mixed_layer_square (hR : 0<R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (T : S → ComplexSlots J k) :
    cMass (layerIntegral U R w (mixedSlots (A₀) (Y₀) T))≤
      (cost)*((∫ t,‖w t‖^2 ∂μ)*(∑ i,cMass (T i))) := by
  have b (v i) : MemLp (tripleTail U w T v i) 2 μ :=
    weighted_cont_mem hw (propagate_continuous U (T i) v)
  rw [mixed_layer_identity U _ _ hw]
  apply (mixed_free_bound hν he hs e y c hR hc decay b).trans
  have cp := mixed_cost_pos (ν:=ν) hc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←integral_mul_const]
  have wi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  apply integral_mono_ae (integrable_finset_sum _ (fun v _ => signal_energy_integrable b v))
    (wi.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [cMass,tripleTail,norm_mul,mul_pow,←mul_sum]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    propagate_contract hν zero_le_one he hs ht.1 (T i)) (sq_nonneg _)

/-- The factorial is paid only after the ordered stationary estimate.
The tail keeps its original labels and physical volume. -/
theorem mixed_mean_power (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (T : S → ComplexSlots J k) {D : ℝ} (mass : (∑ i,cMass (T i))≤D*Vol) :
    slabPower H (harmonicMean U R (energyAppellTensor U H (mixedSlots (A₀) (Y₀) T)))≤
      ((k+3).factorial:ℝ)*(cost)*D/R := by
  have u := mixed_layer_square hν he hs e y c hR hc decay (mean_weight R) T
  rw [mean_weight_square hR] at u
  have v := slab_volume_pos (n:=n) (M:=M)
  have cp := mixed_cost_pos (ν:=ν) hc
  rw [harmonic_tensor_mean hν he hs hR]
  apply (ordered_wick_power hν he hs _).trans
  have g := u.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left mass (by positivity : 0≤1/R)) (by positivity))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g
    (by positivity : 0≤((k+3).factorial:ℝ))) v.le).trans
  exact le_of_eq (by field_simp)

end
end SlabHeat3D.EulerSum
