import SlabHeat3D.Birth215Physical
import SlabHeat3D.GrowingLastTerm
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

/-- R24 §6 uses the same least geometric cutoff as R21, after K
undamped levels. The original layer l does not enter this cutoff. -/
def last221 (K n : ℕ) := K+windowCount n

theorem flat221 (l K : ℕ) : product215 l K K=1 := by
  suffices ∀ i≤K,product215 l K i=1 from this K le_rfl
  intro i
  induction i with
  | zero => simp [product215]
  | succ i ih =>
    intro h
    rw [product215,ih (by omega)]
    simp [q215,damping214,h]

theorem damp221 (l K h : ℕ) :
    damping214 l K (K+h+1)=((2*(l+(K+h+1))+4:ℕ):ℝ)*Real.exp (windowExponent h) := by
  rw [damping214,if_neg (by omega),show K+h+1-K-1=h by omega]
  rfl

theorem q_discount221 (l K h : ℕ) :
    q215 l K (K+h+1)≤Real.exp (-(windowExponent h/2)) := by
  rw [q215,damp221,Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  rw [Real.exp_half]
  apply Real.sqrt_le_sqrt
  have j : (1:ℝ)≤((2*(l+(K+h+1))+4:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤2*(l+(K+h+1))+4)
  exact (le_mul_of_one_le_left (Real.exp_pos _).le j).trans (le_add_of_nonneg_left zero_le_one)

theorem product_discount221 (l K h : ℕ) :
    product215 l K (K+h)≤Real.exp (-(windowTotal h/2)) := by
  induction h with
  | zero => simp [flat221,windowTotal]
  | succ h ih =>
    rw [←Nat.add_assoc,product215,window_total_step,add_div,neg_add,Real.exp_add]
    exact mul_le_mul ih (q_discount221 ..) (q_pos215 ..).le (Real.exp_pos _).le

theorem last_product221 (l K n : ℕ) (hn : 0<n) :
    product215 l K (last221 K n)≤(n:ℝ)^(-(3:ℝ)/4) := by
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n)]
  refine (product_discount221 ..).trans (Real.exp_le_exp.mpr ?_)
  have h := window_reaches n
  unfold windowTarget at h
  linarith

end
end SlabHeat3D.EulerSum
