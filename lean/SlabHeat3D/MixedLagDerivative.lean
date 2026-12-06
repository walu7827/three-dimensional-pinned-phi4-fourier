import SlabHeat3D.MixedBackwardScale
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
variable {R : ℝ}

open Matrix

theorem coefficient_drift_commute (B : Root) (v : J → ℝ) (t : ℝ) :
    (energyDriftMatrix B)ᵀ *ᵥ oneCoefficientFlow B t v=
      oneCoefficientFlow B t ((energyDriftMatrix B)ᵀ *ᵥ v) := by
  apply (one_coefficient_flow_derivative B v t).unique
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const (oneCoefficientOperator B) t).clm_apply (hasDerivAt_const t v)

def lagRow44 (B : Root) (c : Bool) (i : S) := siteReadingRow B⁻¹ c i

def forward44 (B : Root) (t : ℝ) (c d : Bool) (i j : S) :=
  lagRow44 B c i ⬝ᵥ oneCoefficientFlow B t (lagRow44 B d j)

theorem momentum_end44 (t : ℝ) (v : J → ℝ) (j : S) :
    v ⬝ᵥ oneCoefficientFlow U t (lagRow44 U true j)=
      (energyDriftMatrix U *ᵥ v) ⬝ᵥ oneCoefficientFlow U t (lagRow44 U false j) := by
  unfold lagRow44
  rw [←transpose_position_sign hν zero_le_one he hs j,←coefficient_drift_commute,
    dotProduct_mulVec,vecMul_transpose]

/-- The argument s runs backwards from lag t. The initial momentum
is the s derivative, final momentum has the opposite sign. -/
theorem mixed_derivatives44 (t : ℝ) (i j : S) :
    let f := backwardReading U t (energyPositionRow U⁻¹ i) (energyPositionRow U⁻¹ j)
    forward44 U t false false i j=f 0 ∧
    forward44 U t true false i j=deriv f 0 ∧
    forward44 U t false true i j= -deriv f 0 ∧
    forward44 U t true true i j= -iteratedDeriv 2 f 0 := by
  dsimp only
  rw [backward_initial_momentum hν zero_le_one he hs,backward_iterated,backwardReading,sub_zero]
  have a : energyDriftMatrix U *ᵥ lagRow44 U false i= -lagRow44 U true i :=
    drift_position_sign hν zero_le_one he hs i
  have e (l : S) : energyPositionRow U⁻¹ l=lagRow44 U false l := (position_site_row _ _).symm
  simp only [forward44,momentum_end44 hν he hs,backwardRow,e,a,neg_neg,neg_dotProduct,
    initialReading,backwardReading,sub_zero]
  exact ⟨trivial,rfl,rfl,trivial⟩

def momentumCost44 (ν C : ℝ) :=
  secondCost C (driftCost ν 1^27*(1/ν^2))+
    (driftCost ν 1^2*(1/ν^2))/secondDecay 52

theorem momentum_decay44 {C t : ℝ} (hc : 0≤C) (ht : 0≤t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (i j : S) :
    |forward44 U t true true i j|≤momentumCost44 ν C*secondDecay t := by
  have dc : 0≤driftCost ν 1 := zero_le_one.trans (drift_cost_one zero_le_one)
  have hd : 0≤driftCost ν 1^27*(1/ν^2) := by positivity
  have a := second_cost_nonneg hc hd
  have w : 0<secondDecay 52 := by unfold secondDecay; positivity
  have p : 0≤secondDecay t := by unfold secondDecay; positivity
  rw [(mixed_derivatives44 hν he hs t i j).2.2.2,abs_neg,momentumCost44]
  by_cases large : 52≤t
  · have v := second_backward_decay large hc hd
      (show ContDiff ℝ 27 (backwardReading U t (energyPositionRow U⁻¹ i)
        (energyPositionRow U⁻¹ j)) by
          simpa using backward_smooth U t (energyPositionRow U⁻¹ i) (energyPositionRow U⁻¹ j) 27)
      (fun s h => (position_reading_le_maximum U U⁻¹ (t-s) i j).trans
        (decay _ ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩))
      (fun s h => backward_position_bound hν zero_le_one he hs j i t s h.2 27)
    exact v.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p)
  · have v := backward_position_bound hν zero_le_one he hs j i t 0 ht 2
    have b : secondDecay 52≤secondDecay t :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    refine v.trans ?_
    exact (div_mul_cancel₀ _ w.ne').symm.le.trans
      (mul_le_mul (le_add_of_nonneg_left a) b w.le (by positivity))

end
end SlabHeat3D.EulerSum
