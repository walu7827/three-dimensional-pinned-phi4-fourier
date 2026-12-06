import SlabHeat3D.BulkPacketIntegral
import SlabHeat3D.TransportedPacketAction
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

variable {ν ε : ℝ} (p : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p (by norm_num : (0:ℝ)≤1) he hs
local notation "Quad" => J → J → ℂ

/-- Majorize every cell, including grazing rays and collisions at endpoints. -/
theorem bulk_action_bound {H : Quad} {C : ℝ} (cp : 0≤C)
    (c : ∀ v,cLength (fun i => ∑ j,H i j*v j)≤C*cLength v)
    (hn : 0<n) {B : ℝ} (hb : 0≤B) (η : ℝ) (v : J → ℂ) :
    cLength (fun i => ∑ j,bulkHessian W H B (η/n) i j*v j)≤B*C*cLength v := by
  have zero (A : Quad) : packetResidual A 0 v=(fun i => ∑ j,A i j*v j) := by
    funext i
    simp [packetResidual]
  have h := bulk_residual_integral W H hn hb η v (f := fun _ => 0)
    (by simp) (b := fun _ => C*cLength v) (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      simpa only [zero] using
        transported_action_bound p he hs cp c (mul_nonneg (Nat.cast_nonneg n) ha.1.le) v)
  simpa only [zero,mul_zero,integral_zero,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul,mul_assoc] using h

theorem time_residual_bound {H : Quad} {C : ℝ} (cp : 0≤C)
    (c : ∀ v,cLength (fun i => ∑ j,H i j*v j)≤C*cLength v)
    {v : J → ℂ} (hv : cLength v=1) {a : ℝ} (ha : 0≤a) (f : ℂ) :
    cLength (packetResidual (transportedHessian W H (n*a)) f v)≤C+‖f‖ := by
  have e := transported_action_bound p he hs cp c (mul_nonneg (Nat.cast_nonneg n) ha) v
  rw [hv,mul_one] at e
  exact (coeff_sub (fun i => ∑ j,transportedHessian W H (n*a) i j*v j) (f • v)).trans
    (add_le_add e (by rw [coeff_smul,hv,mul_one]))

theorem time_residual_measurable (U : Matrix (Site n M) (Site n M) ℝ)
    (H : Quad) (v : J → ℂ) {f : ℝ → ℂ} (m : Measurable f) :
    Measurable (fun a => cLength (packetResidual (transportedHessian U H (n*a)) (f a) v)) := by
  have h (i j : J) : Measurable (fun a : ℝ => transportedHessian U H (n*a) i j) :=
    ((transport_cont U H i j).comp (continuous_const.mul continuous_id)).measurable
  unfold cLength cMass packetResidual
  apply Measurable.sqrt
  exact Finset.univ.measurable_sum fun i _ =>
    (((Finset.univ.measurable_sum fun j _ => (h i j).mul measurable_const).sub
      (m.mul measurable_const)).norm.pow_const 2)

end
end SlabHeat3D
