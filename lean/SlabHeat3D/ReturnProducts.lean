import SlabHeat3D.ReturnSandwich
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ

def returnLink (P R : I → J → ℂ) (i l : I) := ∑ j,P i j*R l j

def returnMomentum (P : I → J → ℂ) (i l : I) := P i (.inr l)

/-- R12 §3 in the Hessian convention. The common first factor in
all three products is the position covariance. -/
def returnProducts (P R Y : I → J → ℂ) (a b : J) :=
  let H := returnLink P R
  let m := returnMomentum P
  18*returnSymmetric (fun i l => H i l*m i l*H i l) Y R a b+
    36*returnSymmetric (fun i l => H i l*m i l*returnLink Y R i l) P R a b+
    18*returnSymmetric (fun i l => H i l*returnMomentum Y i l*H i l) P R a b

theorem return_products_eq (U : Root) (A : Quad) (t : ℝ) :
    fourthOutput U A t=returnProducts
      (fun i j => (oneCoefficientFlow U t (energyTestRow U (siteTestRow i)) j:ℂ))
      (fun l j => (energyTestRow U (siteTestRow l) j:ℂ)) (flowedMomentumRow U A t) := by
  funext a b
  rw [fourth_output_blocks]
  simp only [returnProducts,returnSymmetric,returnSandwich,cPair,mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  simp only [fourthBlock,returnLink,returnMomentum,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  ring

theorem return_products_bound {P R Y : I → J → ℂ} {D L K : ℝ}
    (d : 0≤D) (l : 0≤L) (k : 0≤K) (p : ReturnFrame P L) (r : ReturnFrame R L)
    (y : ReturnFrame Y K) (m : ReturnFrame (returnMomentum P) L)
    (v : ReturnFrame (returnMomentum Y) K) (h : ∀ i j,‖returnLink P R i j‖≤D) :
    PairBound (returnProducts P R Y) (144*K*L^4*D) := by
  have a : ReturnFrame (returnLink P R) (L*L) := return_frame_join l l p r
  have b : ReturnFrame (returnLink Y R) (K*L) := return_frame_join k l y r
  have u := input_pair_scale (return_symmetric_bound d l (mul_nonneg l l) h m a y r) 18
  have w := input_pair_scale (return_symmetric_bound d l (mul_nonneg k l) h m b p r) 36
  have z := input_pair_scale (return_symmetric_bound d k (mul_nonneg l l) h v a p r) 18
  have g := return_pair_add (return_pair_add u w) z
  norm_num at g
  convert g using 1
  ring

end
end SlabHeat3D
