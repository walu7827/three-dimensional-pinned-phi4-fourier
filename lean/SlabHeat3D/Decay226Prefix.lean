import SlabHeat3D.Decay226Front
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

def frontCost226 (l : ℕ) (ℓ a U D : ℝ) :=
  ℓ*(degree226 l 1*Real.sqrt (2*D/a)*(∑' i,square226 i)+degree226 l 0*U)

theorem prefix226 (ap : 0<a) (lp : 0≤ℓ) (dp : 0≤δ) {U D : ℝ} {N L : ℕ → ℝ}
    (np : ∀ i,0≤N i) (init : N 0≤U) (step : step226 l K a c N L)
    (decay : ∀ i≤K,L i*((i:ℝ)+1)^10≤D) :
    (∑ i ∈ range (K+1),weight222 l K ℓ δ i*N i)≤δ*frontCost226 l ℓ a U D := by
  let R := degree226 l 1*Real.sqrt (2*D/a)
  have rp : 0≤R := mul_nonneg (degree_pos226 ..).le (Real.sqrt_nonneg _)
  have h : (∑ i ∈ range (K+1),degree226 l i*N i)≤R*(∑' i,square226 i)+degree226 l 0*U := by
    rw [sum_range_succ']
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left init (degree_pos226 ..).le)
    refine (sum_le_sum (g:=fun i => R*square226 i) (fun i hi =>
      front_term226 ap np step decay i (mem_range.mp hi))).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (square_sum226.sum_le_tsum _ (fun i _ =>
      (square_pos226 i).le)) rp
  have eq : (∑ i ∈ range (K+1),weight222 l K ℓ δ i*N i)=
      ℓ*δ*(∑ i ∈ range (K+1),degree226 l i*N i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [weight222,damping214,if_pos (Nat.le_of_lt_succ (mem_range.mp hi)),zero_add,
      degree226,mul_assoc]
  rw [eq]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg lp dp)).trans_eq
    (by unfold frontCost226 R; ring)

end
end SlabHeat3D.EulerSum
