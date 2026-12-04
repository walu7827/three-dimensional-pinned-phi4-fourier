import SlabHeat3D.NativeLegs
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {ι : Type*} [Fintype ι]

def gridMass (X : ι → ι → ℝ) := ∑ i, legMass (X i)
def gridLength (X : ι → ι → ℝ) := Real.sqrt (gridMass X)

def crossLeft (A Y : ι → ι → ℝ) (i k j : ι) := A j i*Y j k
def crossRight (B X : ι → ι → ℝ) (i k j : ι) := B j k*X i j

theorem grid_mass_nonneg (X : ι → ι → ℝ) : 0≤gridMass X :=
  sum_nonneg fun _ _ => leg_mass_nonneg _

theorem grid_mass_swap (X : ι → ι → ℝ) : gridMass (fun i j => X j i)=gridMass X := by
  unfold gridMass legMass
  rw [sum_comm]

theorem left_square {A : ι → ι → ℝ} {L : ℝ} (a : ∀ j, legMass (A j)≤L^2)
    (Y : ι → ι → ℝ) :
    (∑ i, ∑ k, legLength (crossLeft A Y i k)^2)≤L^2*gridMass Y := by
  simp only [leg_length_sq,legMass,crossLeft,mul_pow]
  calc
    _ = ∑ j, legMass (A j)*legMass (Y j) := by
      simp_rw [show ∀ i, (∑ k, ∑ j, A j i^2*Y j k^2)=∑ j, ∑ k, A j i^2*Y j k^2
        from fun _ => sum_comm]
      rw [sum_comm]
      simp only [legMass,Finset.sum_mul,Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ _ := by
      unfold gridMass
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (a j) (leg_mass_nonneg _)

theorem right_square {B : ι → ι → ℝ} {L : ℝ} (b : ∀ j, legMass (B j)≤L^2)
    (X : ι → ι → ℝ) :
    (∑ i, ∑ k, legLength (crossRight B X i k)^2)≤L^2*gridMass X := by
  have h := left_square b (fun i j => X j i)
  rw [grid_mass_swap] at h
  rw [sum_comm]
  exact h

def crossCost (A B X Y : ι → ι → ℝ) (i k : ι) :=
  legLength (crossLeft A Y i k)*legLength (crossRight B X i k)

theorem cross_cost_nonneg (A B X Y : ι → ι → ℝ) (i k : ι) : 0≤crossCost A B X Y i k :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem cross_cost_sum {A B : ι → ι → ℝ} {L : ℝ} (p : 0≤L)
    (a : ∀ j, legMass (A j)≤L^2) (b : ∀ j, legMass (B j)≤L^2)
    (X Y : ι → ι → ℝ) :
    (∑ i, ∑ k, crossCost A B X Y i k)≤L^2*gridLength X*gridLength Y := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun z : ι × ι => legLength (crossLeft A Y z.1 z.2))
    (fun z => legLength (crossRight B X z.1 z.2))
  simp only [Fintype.sum_prod_type] at c
  apply c.trans
  apply (mul_le_mul (Real.sqrt_le_sqrt (left_square a Y)) (Real.sqrt_le_sqrt (right_square b X))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul (sq_nonneg L),Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq p]
  unfold gridLength
  ring

end
end SlabHeat3D
