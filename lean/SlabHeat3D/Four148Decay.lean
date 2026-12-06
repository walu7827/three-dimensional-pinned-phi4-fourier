import SlabHeat3D.Four148Collect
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
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Matrix
local notation "K" => physicalHartree n M p zero_le_one a s

/-- Convert the position covariance column to the physical position
coefficient with the original stiffness, including the boundary rows. -/
theorem positionFour148 (A : Mat) (t : ℝ) (v : Fin 4) (h : v≠3) (i l : S) :
    native44 U A t v i (.inl l)=
      ((∑ j,K l j*newLegEntry U t false i j:ℝ):ℂ) := by
  have e : fourLabelRows U A t i v=fun b => (initialReading U t i b:ℂ) := by
    fin_cases v <;> first | rfl | exact (h rfl).elim
  have w : K*U⁻¹=U := by
    rw [←physical_energy_root_square p zero_le_one a s,Matrix.mul_assoc,
      (physical_energy_root_inverse p zero_le_one a s).2.1,mul_one]
  have f (b : J) : chartEntry U b (.inl l)=∑ j,K l j*siteReadingRow U⁻¹ false j b := by
    cases b with
    | inl x =>
      change U x l=∑ j,K l j*U⁻¹ j x
      have sym : U x l=U l x := congrArg (fun D : Root => D l x)
        (forward_root_symmetric p zero_le_one a s)
      exact sym.trans (congrArg (fun D : Root => D l x) w.symm)
    | inr x => simp [siteReadingRow,chartEntry]
  rw [native44,e]
  simp only [vecMul,dotProduct,complexChart,f,newLegEntry,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def decayCost148 (ν C : ℝ) := forwardCost ν 1*newLegCost ν 1 C

/-- The same integrable d(t) applies to either physical component of
each ordinary propagated leg. The fourth label may carry the Hessian. -/
theorem decayFour148 (A : Mat) {t C : ℝ} (ht : 0≤t) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (v : Fin 4) (h : v≠3) (i : S) (j : J) :
    ‖native44 U A t v i j‖≤decayCost148 ν C*markDecay t := by
  have b := new_leg_entry_bound p zero_le_one a s ht c.le decay
  have z := mul_nonneg (new_leg_cost_pos (ν:=ν) zero_le_one c).le (mark_decay_pos ht).le
  rw [decayCost148,mul_assoc]
  cases j with
  | inl l =>
    rw [positionFour148 p a s A t v h i l,Complex.norm_real,Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (forward_stiffness_row p zero_le_one a s l) z))
    rw [sum_mul]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (b false i j) (abs_nonneg _)
  | inr l =>
    change ‖returnMomentum (native44 U A t v) i l‖≤_
    rw [(decaying_leg44 p a s A t v h i l).1,Complex.norm_real,Real.norm_eq_abs]
    exact (b true i l).trans (le_mul_of_one_le_left z (forward_cost_one zero_le_one))

end
end SlabHeat3D.EulerSum
