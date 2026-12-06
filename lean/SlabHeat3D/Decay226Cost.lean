import SlabHeat3D.Decay226End
import SlabHeat3D.Decay226Tail
import SlabHeat3D.Decay226Prefix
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

/-- Combine the first K+1 layers and the damped tail. The auxiliary
polynomial, subsequence, and layer limits may all change with K. -/
theorem cost226 (l : ℕ) (lp : 0≤ℓ) (cp : 0<c) (large : 40*c+1<a)
    {U V : ℝ} (up : 0≤U) (vp : 0≤V) :
    ∃ C : ℝ,0≤C ∧ ∀ (K : ℕ) (δ : ℝ),0≤δ → δ≤square226 K →
      ∀ N L : ℕ → ℝ,(∀ i,0≤N i ∧ 0≤L i) → (N 0≤U ∧ L 0≤V) →
      step226 l K a c N L → Summable (fun i => weight222 l K ℓ δ i*N i) →
      (∑' i,weight222 l K ℓ δ i*N i)≤C*square226 K := by
  have ap : 0<a := by linarith
  obtain ⟨D,_,decay⟩ := product226 l cp large vp
  have front : 0≤frontCost226 l ℓ a U D :=
    mul_nonneg lp (add_nonneg
      (mul_nonneg (mul_nonneg (degree_pos226 ..).le (Real.sqrt_nonneg _)) square_total226)
      (mul_nonneg (degree_pos226 ..).le up))
  have tail := tailCost_nonneg226 l c lp
  refine ⟨frontCost226 l ℓ a U D+tailCost226 l ℓ c*Real.sqrt D,
    add_nonneg front (mul_nonneg tail (Real.sqrt_nonneg _)),?_⟩
  intro K δ ep small N L pos init step sm
  have np := fun i => (pos i).1
  have q := fun i => (pos i).2
  have b := decay K N L q init.2 step
  have h := (prefix226 ap lp ep np init.1 step b).trans
    (mul_le_mul_of_nonneg_right small front)
  have e := (tail226 ap cp lp (small.trans (square_le226 K)) np q step sm).trans
    (mul_le_mul_of_nonneg_left (end226 (q K) (b K le_rfl)) tail)
  rw [←sm.sum_add_tsum_nat_add (K+1)]
  exact (add_le_add h e).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
