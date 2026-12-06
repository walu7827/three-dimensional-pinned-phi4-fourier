import SlabHeat3D.FourthContractions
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
/-- Hessian convention of (112). Symmetrizing the surviving rows
cancels the 1/2 in wickTwo. -/
def fourthPairMatrix (r p : J → ℝ) : Quad :=
  fun a b => (r a:ℂ)*p b+(p a:ℂ)*r b

def fourthCrossMatrix (p q r : J → ℝ) : Quad :=
  ((6*(p ⬝ᵥ r)^2:ℝ):ℂ) • fourthPairMatrix r q+
    ((12*(p ⬝ᵥ r)*(q ⬝ᵥ r):ℝ):ℂ) • fourthPairMatrix r p

abbrev fourthWick (U : Root) (A : Quad) :=
  energyAppellTensor U (referenceGibbs U) (halfSlots A)

theorem fourth_wick_add (U : Root) (A B : Quad) :
    fourthWick U (A+B)=fourthWick U A+fourthWick U B := by
  funext x
  simp only [fourthWick,energyAppellTensor,halfSlots,Pi.add_apply,mul_add,sum_add_distrib]

theorem fourth_wick_scale (U : Root) (z : ℂ) (A : Quad) :
    fourthWick U (z • A)=z • fourthWick U A := by
  funext x
  simp only [fourthWick,energyAppellTensor,halfSlots,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem fourth_wick_sum {α : Type} [Fintype α] (U : Root) (A : α → Quad) :
    fourthWick U (∑ i,A i)=∑ i,fourthWick U (A i) := by
  funext x
  simp only [fourthWick,energyAppellTensor,halfSlots,Finset.sum_apply,mul_sum]
  exact sum_comm

theorem fourth_pair_matrix_read (r p : J → ℝ) :
    fourthWick W (fourthPairMatrix r p)=fun x => (fourthPair W r p x:ℂ) := by
  funext x
  have m (u v : J → ℝ) :
      (∑ a,∑ b,(u a:ℂ)*v b*((energyChart W x a:ℂ)*energyChart W x b-if a=b then 1 else 0))=
        (fourthPair W u v x:ℂ) := by
    simp only [fourthPair,chart_read_value,dotProduct,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_mul,mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,sum_ite_eq,
      Finset.mem_univ,ite_true]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  unfold fourthWick
  rw [harmonic_two_tensor hν unitSpring he hs]
  simp only [wickTwo,fourthPairMatrix,add_mul,sum_add_distrib,m]
  rw [show fourthPair W p r x=fourthPair W r p x by unfold fourthPair; rw [dotProduct_comm p r,mul_comm] ]
  ring

theorem fourth_cross_matrix_read (p q r : J → ℝ) :
    fourthWick W (fourthCrossMatrix p q r)=fun x => (fourthCross W p q r x:ℂ) := by
  funext x
  simp only [fourthCrossMatrix,fourth_wick_add,fourth_wick_scale,
    fourth_pair_matrix_read hν he hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,fourthCross,
    Complex.ofReal_add,Complex.ofReal_mul]

end
end SlabHeat3D
