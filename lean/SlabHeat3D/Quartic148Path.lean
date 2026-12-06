import SlabHeat3D.Four148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

def inputPair148 (A : Mat) : ComplexSlots J 2 := fun y => A (y 0) (y 1)

def firstTime148 (V : Root) (A : Mat) (L T ξ : ℝ) :=
  layerIntegral V T ((Icc L T).indicator (portPhase ξ)) (rawRise V⁻¹ (inputPair148 A))

theorem cutWeight148 (L T ξ : ℝ) :
    MemLp ((Icc L T).indicator (portPhase ξ)) 2 (volume.restrict (Icc 0 T)) := by
  apply MemLp.indicator measurableSet_Icc
  simpa only [one_mul] using weighted_cont_mem (R:=T) (memLp_const (1:ℂ)) (phase_cont ξ)

theorem firstTime148_apply (V : Root) (A : Mat) {L : ℝ} (l : 0≤L) (T ξ : ℝ) (y : Four) :
    firstTime148 V A L T ξ y=
      ∫ t in Icc L T,portPhase ξ t*∑ i,rowTensor (fourLabelRows V A t i) y := by
  have r : rawRise V⁻¹ (inputPair148 A)=
      ∑ i,attachThree (energyPositionRow V⁻¹ i) (momentumRow A i) := rfl
  rw [firstTime148,layer_apply V (cutWeight148 L T ξ),r]
  have sub : Icc L T ⊆ Icc (0:ℝ) T := Icc_subset_Icc_left l
  simp_rw [propagate_sum,propagate_four_rows,Finset.sum_apply]
  have e : (fun t => (Icc L T).indicator (portPhase ξ) t*∑ i,rowTensor (fourLabelRows V A t i) y)=
      (Icc L T).indicator (fun t => portPhase ξ t*∑ i,rowTensor (fourLabelRows V A t i) y) := by
    funext t
    by_cases h : t ∈ Icc L T <;> simp [Set.indicator,h]
  rw [e,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr sub]

/-- R15 (131), first time integral before symmetrization. The moving
lower cut enters as a bounded weight in the stationary path estimate. -/
theorem firstTime148_size {A : Mat} {T C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0<T) (c : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (L ξ : ℝ) :
    layerSize (firstTime148 U A L T ξ)≤threeCost ν C*Real.sqrt T*(Real.sqrt 2*d) := by
  have hw := cutWeight148 L T ξ
  have z := time_size_le ht hw (Eventually.of_forall fun t => by
    by_cases e : t ∈ Icc L T <;> simp [Set.indicator,e,port_phase_unit])
  have q : layerSize (inputPair148 A)≤Real.sqrt 2*d := by
    apply quadratic_input_size _ k
    intro x
    have f := pow_le_pow_left₀ (coeff_nonneg _)
      (return_frame_column (return_frame_flip k (row_frame_of_pair k h)) x) 2
    rw [c_length_sq] at f
    exact f
  exact (raw_rise_size p zero_le_one a s ht c decay hw _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg _)) q
      (layer_size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end
end SlabHeat3D.EulerSum
