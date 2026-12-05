import SlabHeat3D.FourthOutput
import SlabHeat3D.FourLabelRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- R12 §3. The two free rows occur in both orders in the Hessian. -/
def fourthBlock (p r : J → ℝ) (y : J → ℂ) (l : I) (a b : J) : ℂ :=
  let h : ℂ := (p ⬝ᵥ r : ℝ)
  let k := ∑ j,y j*(r j:ℂ)
  let m : ℂ := p (.inr l)
  18*(m*h*h)*(r a*y b+y a*r b) +
    (36*(m*h*k)+18*(y (.inr l)*h*h))*((r a:ℂ)*p b+(p a:ℂ)*r b)

theorem fourth_block_sum (p r : J → ℝ) (q : J → J → ℝ) (d : J → ℂ) (l : I) (a b : J) :
    (∑ j,d j * (((3*p (.inr l):ℝ):ℂ)*fourthCrossMatrix p (q j) r a b+
      (q j (.inr l):ℂ)*fourthCrossMatrix p p r a b)) =
    fourthBlock p r (fun v => ∑ j,(q j v:ℂ)*d j) l a b := by
  have k : (∑ v,(∑ j,(q j v:ℂ)*d j)*(r v:ℂ)) =
      ∑ j,((q j ⬝ᵥ r:ℝ):ℂ)*d j := by
    simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring
  unfold fourthBlock
  rw [k]
  simp only [fourthCrossMatrix,fourthPairMatrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  simp only [mul_add,add_mul,mul_sum,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Sum over the input coordinate before taking any norms. Each of the three
products between i and l retains the common position covariance. -/
theorem fourth_output_blocks (U : Root) (A : Quad) (t : ℝ) (a b : J) :
    fourthOutput U A t a b =
      ∑ i : I,∑ l : I,fourthBlock (oneCoefficientFlow U t (energyTestRow U (siteTestRow i)))
        (energyTestRow U (siteTestRow l)) (flowedMomentumRow U A t i) l a b := by
  simp only [fourthOutput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [fourthSiteMatrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact fourth_block_sum _ _ (fun j => oneCoefficientFlow U t (e j)) (A (.inr i)) l a b

end
end SlabHeat3D
