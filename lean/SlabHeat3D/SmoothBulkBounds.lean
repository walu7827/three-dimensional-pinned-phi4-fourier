import SlabHeat3D.BulkFejer
import SlabHeat3D.QuantizedLimit
import SlabHeat3D.PairMatrixBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

private theorem symbol_action {D : Bool → Bool → ℂ} {K : ℝ} (p : 0≤K)
    (h : ∀ i j,‖D i j‖≤K) (v : Bool → ℂ) :
    cLength (fun i => ∑ j,D i j*v j)≤(2*K)*cLength v := by
  have a (i : Bool) : ‖∑ j,D i j*v j‖≤K*(‖v true‖+‖v false‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_bool,mul_add,norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (h i true) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (h i false) (norm_nonneg _))
  apply coeff_of_square (by positivity)
  simp only [cMass,Fintype.sum_bool]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Fintype.sum_bool] using a true) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Fintype.sum_bool] using a false) 2)).trans ?_
  nlinarith only [sq_nonneg (K*(‖v true‖-‖v false‖))]

variable {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) (f : C(PacketPoint,ℂ))
    {C : ℝ} (cp : 0≤C) (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤C)
include hν hb cp b

/-- The sliding interval estimate after (51) applies to exactly the
output polynomials of (113). The size threshold may depend on the order. -/
theorem bulk_quantized_bound (η : ℝ) (j : ℕ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] :
    ∀ᶠ n in atTop,quantizedNorm (bulkFejer ν B η f j) n (m n)≤4*(B*C)+1 := by
  have h := (bulk_fejer_comparison hν η hb cp b f.continuous).1
  obtain ⟨a,t,u⟩ := quantized_majorant m (bulkFejer ν B η f j)
    (fun i => fejerFreq i.1.2.1)
    (fun i => fejerEntry (bulkEntry ν B η f i.2.1 i.2.2) i.1)
    (fun _ _ => rfl) (C:=2*(2*(B*C))) (by positivity)
    (fun x _ => symbol_action (by positivity) (h j x))
  filter_upwards [t.eventually_lt_const (show 2*(2*(B*C))<4*(B*C)+1 by linarith)] with n hn
  exact (u n).trans hn.le

/-- Uniform in the real frequency, also before the input approximation. -/
theorem original_bulk_bound {ε : ℝ} (he : 0≤ε) (hs : 3*ε<ν^4)
    {u : N → ℂ} (hu : cMass u=1) (hn : 0<n) (η : ℝ) :
    ‖energyOp (bulkHessian (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs)
      (packetHessian u f) B (η/n))‖≤B*C := by
  have h := packet_hessian_bound (M:=M) hu f.continuous cp b
  apply energy_op_bound _ (mul_nonneg hb cp)
  exact bulk_action_bound hν he hs cp
    (matrix_pair_action (A:=packetHessian (M:=M) u f) cp h) hn hb η

end
end SlabHeat3D
