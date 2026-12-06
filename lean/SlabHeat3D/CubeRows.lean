import SlabHeat3D.PathTripleIntegral
import SlabHeat3D.CrossingTimeSchur
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem cube_row_bound {α : Type*} [Fintype α] (a b : α → ℝ) (L : α → α → ℝ)
    {D F : ℝ} (hd : 0≤D) (maxi : ∀ i j,|L i j|≤D)
    (row : ∀ i,(∑ j,L i j ^ 2)≤F) (col : ∀ j,(∑ i,L i j ^ 2)≤F) :
    2*(∑ i,∑ j,(a i*b j)*L i j ^ 3)≤D*F*((∑ i,a i^2)+(∑ j,b j^2)) := by
  have step (i j : α) : 2*((a i*b j)*L i j ^ 3)≤
      D*(a i^2*L i j^2+b j^2*L i j^2) := by
    have x : 2*|a i*b j|≤a i^2+b j^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a i|-|b j|),sq_abs (a i),sq_abs (b j)]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul x (maxi i j) (abs_nonneg _) (by positivity)) (sq_nonneg (L i j))
    have g := le_abs_self (a i*b j*L i j)
    rw [abs_mul] at g
    linarith only [h,mul_le_mul_of_nonneg_right g (sq_nonneg (L i j))]
  have left : (∑ i,∑ j,a i^2*L i j^2)≤(∑ i,a i^2)*F := by
    simp only [←mul_sum,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have right : (∑ i,∑ j,b j^2*L i j^2)≤(∑ j,b j^2)*F := by
    rw [sum_comm]
    simp only [←mul_sum,sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col j) (sq_nonneg _)
  calc
    _ ≤ ∑ i,∑ j,D*(a i^2*L i j^2+b j^2*L i j^2) := by
      simp only [mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => by simpa only [mul_add] using step i j
    _ ≤ _ := by
      simp only [←mul_sum]
      simp only [sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add left right) hd]

theorem lag_square_rows (x : ℝ) (i : I) :
    (∑ j,lagCov U x i j ^ 2)≤(1/ν^2)^2 ∧
    (∑ j,lagCov U x j i ^ 2)≤(1/ν^2)^2 := by
  by_cases h : x<0
  · simpa only [lagCov,if_pos h,legMass] using
      physical_position_row_column hν hg he hs (neg_nonneg.mpr h.le) i
  · simpa only [lagCov,if_neg h,legMass] using
      (physical_position_row_column hν hg he hs (le_of_not_gt h) i).symm

theorem lag_entry_bound (B : Mat) (x : ℝ) (i j : I) :
    |lagCov B x i j|≤positionMaximum B B⁻¹ |x| := by
  by_cases h : x<0
  · rw [lagCov,if_pos h,abs_of_neg h]
    exact position_reading_le_maximum _ _ _ _ _
  · rw [lagCov,if_neg h,abs_of_nonneg (le_of_not_gt h)]
    exact position_reading_le_maximum _ _ _ _ _
end
end SlabHeat3D
