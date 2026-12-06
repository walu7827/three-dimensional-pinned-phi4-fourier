import SlabHeat3D.BackwardCovariance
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


theorem backward_row_length (a : J → ℝ) (r : ℕ) :
    legLength (backwardRow U a r)≤driftCost ν g ^ r*legLength a := by
  have hc : 0≤driftCost ν g := le_trans zero_le_one (drift_cost_one hg)
  induction r with
  | zero => simp [backwardRow]
  | succ r ih =>
    have g := leg_length_bound (v:=backwardRow U a (r+1)) (w:=backwardRow U a r) hc
      (by simpa only [backwardRow,legMass,Pi.neg_apply,neg_sq,Matrix.mulVec,dotProduct] using
        energy_drift_bound hν hg he hs (backwardRow U a r))
    exact g.trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (by rw [pow_succ]; ring))

theorem backward_position_bound (i j : I) (u s : ℝ) (ht : s≤u) (r : ℕ) :
    |iteratedDeriv r (backwardReading U u (energyPositionRow U⁻¹ j)
      (energyPositionRow U⁻¹ i)) s|≤driftCost ν g ^ r*(1/ν^2) := by
  have hc : 0≤driftCost ν g := le_trans zero_le_one (drift_cost_one hg)
  have a := Real.sqrt_le_sqrt (physical_position_length hν hg he hs j)
  have b := Real.sqrt_le_sqrt ((physical_one_coefficient_mass hν hg he hs
    (energyPositionRow U⁻¹ i) (sub_nonneg.mpr ht)).trans (physical_position_length hν hg he hs i))
  rw [backward_iterated,backwardReading]
  refine (abs_leg_dot_le _ _).trans ((mul_le_mul
    ((backward_row_length hν hg he hs _ r).trans (mul_le_mul_of_nonneg_left a (pow_nonneg hc r)))
    b (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hc r) (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

omit [NeZero M] in
theorem position_site_row (B : Mat) (j : I) :
    siteReadingRow B false j=energyPositionRow B j := by
  funext x; cases x <;> rfl

/-- Differentiation in the initial time gives the momentum reading
with the sign in R10 (83), since the lag is u−s. -/
theorem backward_initial_momentum (i j : I) (u : ℝ) :
    deriv (backwardReading U u (energyPositionRow U⁻¹ j) (energyPositionRow U⁻¹ i)) 0=
      siteReadingRow U⁻¹ true j ⬝ᵥ initialReading U u i := by
  rw [(backward_reading_deriv U u _ _ 0).deriv,←position_site_row U⁻¹ j,
    drift_position_sign hν hg he hs,neg_neg,backwardReading,sub_zero]
  rfl

end
end SlabHeat3D
