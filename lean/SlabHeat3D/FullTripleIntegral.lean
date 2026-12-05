import SlabHeat3D.FreshTimeCost
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem propagate_continuous (B : Mat) (K : ComplexSlots J k) (v : Fin k → J) :
    Continuous (fun t => propagateSlots B t K v) := by
  have a := coefficient_cont B
  unfold propagateSlots tensorEntry
  fun_prop

theorem layer_apply (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : ComplexSlots J k) (v : Fin k → J) :
    layerIntegral B R w K v=∫ t,w t*propagateSlots B t K v ∂μ :=
  eval_integral (f:=fun t => w t • propagateSlots B t K)
    (fun x => (weighted_cont_mem hw (propagate_continuous B K x)).integrable (by norm_num)) v

theorem full_three_mass (K : ComplexSlots J (k+3)) :
    cMass K=∑ v : Fin k → J,cMass (fun x : J × J × J =>
      K (slotCons x.1 (slotCons x.2.1 (slotCons x.2.2 v)))) := by
  unfold cMass
  rw [sum_slot_head]
  simp_rw [sum_slot_head (k:=k+1),sum_slot_head (k:=k)]
  rw [sum_comm (s:=(univ : Finset (Fin k → J)))]
  simp only [Fintype.sum_prod_type]

def tripleTail (B : Mat) (w : ℝ → ℂ) (T : I → ComplexSlots J k)
    (v : Fin k → J) (i : I) (t : ℝ) := w t*propagateSlots B t (T i) v

theorem full_triple_identity (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (T : I → ComplexSlots J k) :
    cMass (layerIntegral B R w (newTriple B T))=
      ∑ v,cMass (fun x => ∫ t,threeSignal B (tripleTail B w T v) x t ∂μ) := by
  rw [full_three_mass]
  apply sum_congr rfl; intro v _
  congr 1; funext x
  rw [layer_apply B hw]
  apply integral_congr_ae; filter_upwards with t
  simp only [newTriple,propagate_sum,propagate_three,sum_apply]
  simp only [attachThree,attachLeg,
    slot_head_cons,slot_tail_cons,mul_sum,threeSignal,initialThree,initialReading,
    tripleTail,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- The full norm uses the three-leg time estimate before any marks
are selected. Propagation of the remaining k legs is contractive. -/
theorem full_triple_square (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ r ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (T : I → ComplexSlots J k) :
    cMass (layerIntegral U R w (newTriple U T))≤
      12*(C*(1/ν^2)^2)*((∫ t,‖w t‖^2 ∂μ)*(∑ i,cMass (T i))) := by
  have b (v i) : MemLp (tripleTail U w T v i) 2 μ :=
    weighted_cont_mem hw (propagate_continuous U (T i) v)
  rw [full_triple_identity U hw]
  apply (three_free_bound hν hg he hs hR hc decay b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←integral_mul_const]
  have wi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  apply integral_mono_ae (integrable_finset_sum _ (fun v _ => signal_energy_integrable b v))
    (wi.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [cMass,tripleTail,norm_mul,mul_pow,←mul_sum]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => propagate_contract hν hg he hs ht.1 (T i))
    (sq_nonneg _)

end
end SlabHeat3D
