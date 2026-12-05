import SlabHeat3D.SlabOperatorNorm
import SlabHeat3D.SlidingQuantization
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {ι : Type*} [Fintype ι] (m : ℕ → ℕ) [∀ n,NeZero (m n)]

def quantizedNorm (P : ι → SlabMode) (n M : ℕ) [NeZero M] :=
  ‖energyOp (slabQuantize (n:=n) (M:=M) P)‖

/-- Fix the polynomial first. A majorant converging to the symbol bound
also gives eventual operator bounds for the products in (52). -/
theorem quantized_majorant (P : ι → SlabMode) (p : ι → ℤ) (c : ι → ℂ)
    (hp : ∀ i X,(P i).coeff X=c i*fourier (p i) (unitAngle X))
    {C : ℝ} (cp : 0≤C)
    (hc : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ w : Bool → ℂ,
      cLength (fun i => ∑ j,slabSymbol P x i j*w j)≤C*cLength w) :
    ∃ a : ℕ → ℝ,Tendsto a atTop (𝓝 C) ∧ ∀ n,quantizedNorm P n (m n)≤a n := by
  refine ⟨fun n => C+∑ i,slideCost (p i) (P i).normal (c i) (n+1).sqrt n,?_,?_⟩
  · have e := tendsto_finset_sum (Finset.univ : Finset ι)
      (fun i _ => slide_cost_limit (p i) (P i).normal (c i))
    simpa using e.const_add C
  · intro n
    apply energy_op_bound _ (add_nonneg cp (sum_nonneg fun i _ => slide_cost_nonneg _ _ _ _ _))
    exact slide_quantize_bound (Nat.sqrt_pos.mpr (Nat.succ_pos n)) (Nat.sqrt_le_self (n+1))
      P p c hp cp hc

end
end SlabHeat3D
