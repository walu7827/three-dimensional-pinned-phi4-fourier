import SlabHeat3D.CrossRows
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

/-- Output first, source second. Negative time is the transpose of the
positive-time covariance, not propagation by a backwards damped flow. -/
def lagCov (V : Matrix I I ℝ) (x : ℝ) (j i : I) :=
  if x<0 then positionReading V V⁻¹ (-x) j i else positionReading V V⁻¹ x i j

def bubbleGrid (V : Matrix I I ℝ) (x : ℝ) (j i : I) := lagCov V x j i ^ 2

theorem bubble_grid_mass (V : Matrix I I ℝ) (x : ℝ) :
    gridMass (bubbleGrid V x)=∑ i : I, ∑ j : I, positionReading V V⁻¹ |x| i j ^ 4 := by
  unfold gridMass legMass bubbleGrid lagCov
  by_cases h : x<0
  · simp only [if_pos h,abs_of_neg h,←pow_mul]
  rw [sum_comm]
  simp only [if_neg h,abs_of_nonneg (le_of_not_gt h),←pow_mul]

theorem bubble_grid_length (V : Matrix I I ℝ) (x : ℝ) :
    gridLength (bubbleGrid V x)=Real.sqrt (Fintype.card I:ℝ)*slabBubble V |x| := by
  have p : 0<(Fintype.card I:ℝ) := by positivity
  rw [gridLength,bubble_grid_mass,slabBubble,Real.sqrt_div (by positivity),
    mul_div_cancel₀ _ (Real.sqrt_pos_of_pos p).ne']

theorem bubble_grid_product (V : Matrix I I ℝ) (x y : ℝ) :
    gridLength (bubbleGrid V x)*gridLength (bubbleGrid V y)=
      (((n:ℝ)+1)*(M:ℝ)^2)*slabBubble V |x| * slabBubble V |y| := by
  have card : (Fintype.card I:ℝ)=((n:ℝ)+1)*(M:ℝ)^2 := by
    simp [Site,Fintype.card_prod,pow_two]
  rw [bubble_grid_length,bubble_grid_length,mul_mul_mul_comm,←sq,
    Real.sq_sqrt (by positivity),card]
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem native_lag_cov (x : ℝ) (j i : I) :
    let H := physicalHartree n M hν hg hε hs
    lagCov U x j i=if x<0 then (hartreeState U U⁻¹ (-x) (H⁻¹.col j,0)).1 i
      else (hartreeState U U⁻¹ x (H⁻¹.col i,0)).1 j := by
  simp only [lagCov,physical_native_position_covariance]

theorem slab_cross_cost {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (x y : ℝ) :
    (∑ i, ∑ k, crossCost (qpLeg U a) (qpLeg U b) (bubbleGrid U x) (bubbleGrid U y) i k)≤
      (1/ν^2)*((((n:ℝ)+1)*(M:ℝ)^2)*slabBubble U |x| * slabBubble U |y|) := by
  have row {t : ℝ} (ht : 0≤t) (j : I) : legMass (qpLeg U t j)≤(1/ν)^2 := by
    rw [div_pow,one_pow]
    exact qp_row_mass hν hg hε hs ht j
  rw [←bubble_grid_product]
  have k := cross_cost_sum (by positivity : 0≤1/ν) (row ha) (row hb) (bubbleGrid U x) (bubbleGrid U y)
  rw [div_pow,one_pow,mul_assoc] at k
  exact k

end
end SlabHeat3D
