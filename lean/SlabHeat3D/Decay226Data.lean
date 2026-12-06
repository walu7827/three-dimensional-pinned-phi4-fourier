import SlabHeat3D.Balance225Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {a c ℓ δ : ℝ} {l K : ℕ}

def degree226 (l i : ℕ) : ℝ := ((2*(l+i)+4:ℕ):ℝ)

theorem degree_pos226 (l i : ℕ) : 0<degree226 l i := by unfold degree226; positivity

/-- The two recursions of (225) with i indexing the preceding layer. -/
def step226 (l K : ℕ) (a c : ℝ) (N L : ℕ → ℝ) : Prop :=
  ∀ i,let d := a+damping214 l K (i+1)
      L (i+1)≤L i/(1+d/(2*(c*degree226 l (i+1)))) ∧ N (i+1)^2≤2*L i/d

def square226 (i : ℕ) : ℝ := 1/((i:ℝ)+1)^2

theorem square_pos226 (i : ℕ) : 0<square226 i := by unfold square226; positivity

theorem square_sum226 : Summable square226 := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  simpa only [square226,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem square_zero226 : Tendsto square226 atTop (𝓝 0) := by
  simpa only [Nat.cofinite_eq_atTop] using square_sum226.tendsto_cofinite_zero

theorem square_total226 : 0≤∑' i,square226 i :=
  tsum_nonneg (fun i => (square_pos226 i).le)

end
end SlabHeat3D.EulerSum
