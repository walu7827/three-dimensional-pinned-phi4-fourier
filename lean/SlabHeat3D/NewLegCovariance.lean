import SlabHeat3D.BackwardDecay
import SlabHeat3D.BackwardRowBound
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

/-- A new position leg born at i is read at j after total time u. -/
def newLegEntry (B : Mat) (u : ℝ) (p : Bool) (i j : I) :=
  siteReadingRow B⁻¹ p j ⬝ᵥ initialReading B u i

theorem new_leg_shift (B : Mat) (t h : ℝ) (p : Bool) (i j : I) :
    readingRowAt B h p j ⬝ᵥ initialReading B t i=newLegEntry B (t+h) p i j := by
  have e : readingRowAt B h p j=oneStateFlow B h (siteReadingRow B⁻¹ p j) :=
    funext (reading_row_state B h p j)
  rw [e,dotProduct_comm,←coefficient_state_flow_duality,newLegEntry,initialReading,
    ←coefficient_add,add_comm h t,dotProduct_comm]
  rfl

theorem new_leg_position (B : Mat) (u : ℝ) (i j : I) :
    newLegEntry B u false i j=positionReading B B⁻¹ u j i := by
  rw [newLegEntry,position_site_row]
  rfl

def newLegCost (ν g C : ℝ) :=
  C+backwardCost C (driftCost ν g ^ 13*(1/ν^2))+
    (driftCost ν g*(1/ν^2))/markDecay 24

include hg in
theorem new_leg_cost_pos {C : ℝ} (hc : 0<C) : 0<newLegCost ν g C := by
  have dc : 0≤driftCost ν g := le_trans zero_le_one (drift_cost_one hg)
  have b := backward_cost_nonneg hc.le (show 0≤driftCost ν g ^ 13*(1/ν^2) by positivity)
  have p := mark_decay_pos (show (0:ℝ)≤24 by norm_num)
  unfold newLegCost
  positivity

theorem new_leg_entry_bound {u C : ℝ} (hu : 0≤u) (hc : 0≤C)
    (decay : ∀ r ∈ Icc (0:ℝ) u,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (p : Bool) (i j : I) : |newLegEntry U u p i j|≤newLegCost ν g C*markDecay u := by
  have dc : 0≤driftCost ν g := le_trans zero_le_one (drift_cost_one hg)
  have hd : 0≤driftCost ν g ^ 13*(1/ν^2) := by positivity
  have b := backward_cost_nonneg hc hd
  have w := mark_decay_pos hu
  have a := mark_decay_pos (show (0:ℝ)≤24 by norm_num)
  have q : 0≤driftCost ν g*(1/ν^2)/markDecay 24 := by positivity
  unfold newLegCost
  cases p with
  | false =>
    rw [new_leg_position]
    exact (position_reading_le_maximum _ _ _ _ _).trans
      ((decay u ⟨hu,le_rfl⟩).trans (mul_le_mul (by linarith) (position_weight_le hu)
        (by positivity) (by positivity)))
  | true =>
    rw [newLegEntry,←backward_initial_momentum hν hg he hs]
    by_cases large : 24≤u
    · have v := backward_decay large hc hd
        (show ContDiff ℝ 13 (backwardReading U u (energyPositionRow U⁻¹ j)
          (energyPositionRow U⁻¹ i)) by
            simpa using backward_smooth U u (energyPositionRow U⁻¹ j) (energyPositionRow U⁻¹ i) 13)
        (fun s h => (position_reading_le_maximum U U⁻¹ (u-s) j i).trans
          (decay _ ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩))
        (fun s h => backward_position_bound hν hg he hs i j u s h.2 13)
      exact v.trans (mul_le_mul_of_nonneg_right (by linarith) w.le)
    · have v := backward_position_bound hν hg he hs i j u 0 hu 1
      rw [iteratedDeriv_one,pow_one] at v
      apply v.trans
      calc
        _ = driftCost ν g*(1/ν^2)/markDecay 24*markDecay 24 := (div_mul_cancel₀ _ a.ne').symm
        _ ≤ _ := mul_le_mul (by linarith) (mark_decay_anti hu (le_of_not_ge large))
          a.le (by positivity)
end
end SlabHeat3D
