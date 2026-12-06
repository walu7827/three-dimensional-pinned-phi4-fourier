import SlabHeat3D.SlotNorm
import SlabHeat3D.GeneratorBands
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {J : Type*} [Fintype J] {d : ℕ}

/-- Paper coefficient metric including both factorial and volume. -/
def slotMetric (V : ℝ) (a b : SlotArray J d) := (d.factorial:ℝ)*slotPair a b/V

theorem slot_metric_self (V : ℝ) (a : SlotArray J d) :
    slotMetric V a a=(d.factorial:ℝ)*slotSq a/V := by
  simp only [slotMetric,slotPair,slotSq,pow_two]

theorem slot_factorial_ratio (d : ℕ) :
    ((d+3).factorial:ℝ)=((d:ℝ)+3)*((d:ℝ)+2)*((d+1).factorial:ℝ) := by
  rw [Nat.factorial_succ (d+2),Nat.factorial_succ (d+1)]
  push_cast
  ring

section
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J₀" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

theorem physical_slot_factorial_bound {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) (a : SlotArray J₀ (d+1)) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let V := slabVolume n M
    slotMetric V (slotRaise U⁻¹ a) (slotRaise U⁻¹ a)≤
      (((d:ℝ)+1)^2*(d+2:ℝ)*(d+3:ℝ)/ν^6)*slotMetric V a a := by
  intro U V
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.2
  have h := slot_raise_bound U⁻¹ (show 0≤1/ν^2 by positivity)
    (fun z => by rw [show U⁻¹ᵀ=U⁻¹ from inv]; exact physical_energy_inverse_root_bound hν hg he hs z) a
  rw [slot_metric_self,slot_metric_self,slot_factorial_ratio]
  have hv : 0<V := slab_volume_pos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : 0≤((d:ℝ)+3)*(d+2:ℝ)*((d+1).factorial:ℝ))) hv.le).trans_eq ?_
  ring
end


end
end SlabHeat3D
