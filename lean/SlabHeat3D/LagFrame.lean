import SlabHeat3D.OrderedDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

theorem coefficient_add (V : VType) (s t : ℝ) (v : J → ℝ) :
    oneCoefficientFlow V (s+t) v=oneCoefficientFlow V s (oneCoefficientFlow V t v) := by
  let +nondep : NormedAlgebra ℚ ((J → ℝ) →L[ℝ] (J → ℝ)) := .restrictScalars ℚ ℝ _
  unfold oneCoefficientFlow
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  rfl

theorem lag_swap (V : VType) (s t : ℝ) (i j : I) :
    lagCov V (s-t) i j=lagCov V (t-s) j i := by
  rcases lt_trichotomy s t with a|a|a
  · rw [lagCov,lagCov,if_pos (sub_neg.mpr a),if_neg (not_lt.mpr (sub_nonneg.mpr a.le)),neg_sub]
  · subst t
    simp only [sub_self,lagCov,lt_self_iff_false,if_false,positionReading,oneCoefficientFlow,
      zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]
    exact dotProduct_comm _ _
  · rw [lagCov,lagCov,if_neg (not_lt.mpr (sub_nonneg.mpr a.le)),if_pos (sub_neg.mpr a),neg_sub]

theorem lag_forward (V : VType) {s t : ℝ} (h : s≤t) (i j : I) :
    lagCov V (s-t) i j=energyPositionRow V⁻¹ i ⬝ᵥ
      oneCoefficientFlow V (t-s) (energyPositionRow V⁻¹ j) := by
  rw [lag_swap,lagCov,if_neg (not_lt.mpr (sub_nonneg.mpr h))]
  rfl

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem coefficient_contraction (v : J → ℝ) {s : ℝ} (h : 0≤s) :
    legMass (oneCoefficientFlow U s v)≤legMass v := by
  have d (t : ℝ) : HasDerivAt (fun r => legMass (oneCoefficientFlow U r v))
      (-2*legMass (readPorts (oneCoefficientFlow U t v))) t := by
    apply (leg_mass_derivative (one_coefficient_flow_derivative U v t)).congr_deriv
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,energy_drift_matrix_action,
      physical_hartree_drift_dissipation hν hg hε hs,ports_mass]
    ring
  have m := antitone_of_deriv_nonpos (fun t => (d t).differentiableAt) (fun t => by
    rw [(d t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (leg_mass_nonneg _))
  simpa only [oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply] using m h


end
end SlabHeat3D
