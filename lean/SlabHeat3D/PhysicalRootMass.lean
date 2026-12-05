import SlabHeat3D.StiffnessMass
import SlabHeat3D.RootDifference
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs

theorem normalized_stiffness_bound :
    (Real.sqrt (slabVolume n M))⁻¹*Real.sqrt (rootMass (K-barePeriodic ν n M))≤
      3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)) := by
  refine (mul_le_mul_of_nonneg_left (stiffness_mass_bound hν he hs)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  have a : 0<area M := by
    have m := Nat.pos_of_ne_zero (NeZero.ne M)
    unfold area
    positivity
  have b : 0<(n:ℝ)+1 := by positivity
  rw [slabVolume,Real.sqrt_mul b.le,Real.sqrt_div zero_le_one,Real.sqrt_one]
  have p := Real.sqrt_pos_of_pos a
  have q := Real.sqrt_pos_of_pos b
  field_simp

/-- R6 before (52), with the two genuine positive square roots. -/
theorem physical_root_bound :
    (Real.sqrt (slabVolume n M))⁻¹*Real.sqrt (rootMass (U-bareRoot ν n M))≤
      (3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)))/ν := by
  have gap (x : Field n M) : ν^2*(∑ i,x i^2)≤x ⬝ᵥ ((U*U) *ᵥ x) := by
    rw [physical_energy_root_square]
    exact physical_hartree_coercive oneSpring he
      (fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).1 i).1.le) x
  have b := root_difference_mass (physical_energy_root_posDef hν oneSpring he hs)
    (bare_root_positive hν) hν gap
  rw [physical_energy_root_square,bare_root_square hν] at b
  have d := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (sq_nonneg ν),Real.sqrt_sq hν.le] at d
  rw [le_div_iff₀ hν,mul_assoc,mul_comm _ ν]
  exact (mul_le_mul_of_nonneg_left d (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
    (normalized_stiffness_bound hν he hs)

end
end SlabHeat3D
