import SlabHeat3D.BulkHS
import SlabHeat3D.EndpointResidual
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

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ

/-- Exact change t=na in (111). The 1/n and η/n of the original
Hessian both enter this identity. -/
theorem bulk_entry_rescale (U : Mat) (H : Quad) (hn : 0<n) {B : ℝ} (hb : 0≤B)
    (η : ℝ) (i j : J) :
    bulkHessian U H B (η/n) i j=
      ∫ a in Set.Ioc (0:ℝ) B,portPhase η a*transportedHessian U H (n*a) i j := by
  have p : 0<(n:ℝ) := by exact_mod_cast hn
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := B)
    (fun t => portPhase (η/n) t*transportedHessian U H t i j) p.ne'
  have e (a : ℝ) : portPhase (η/n) (n*a)=portPhase η a := by
    unfold portPhase
    rw [←mul_assoc,div_mul_cancel₀ _ p.ne']
  rw [mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (mul_nonneg hb p.le),Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast] at h
  simp_rw [e] at h
  unfold bulkHessian integratedHessian bulkTimeHessian
  simp_rw [mul_left_comm _ (n:ℂ)⁻¹,integral_const_mul]
  exact h.symm

private theorem bulk_row_cont (U : Mat) (H : Quad) (η : ℝ) (v : J → ℂ) (i : J) :
    Continuous (fun a => portPhase η a*(∑ j,transportedHessian U H (n*a) i j*v j)) :=
  (phase_cont η).mul (continuous_finset_sum _ fun j _ =>
    ((transport_cont U H i j).comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem bulk_row_integral (U : Mat) (H : Quad) (hn : 0<n) {B : ℝ} (hb : 0≤B)
    (η : ℝ) (v : J → ℂ) (i : J) :
    (∑ j,bulkHessian U H B (η/n) i j*v j)=
      ∫ a in Set.Ioc (0:ℝ) B,portPhase η a*(∑ j,transportedHessian U H (n*a) i j*v j) := by
  have m (j : J) : IntegrableOn (fun a => portPhase η a*
      (transportedHessian U H (n*a) i j*v j)) (Set.Ioc (0:ℝ) B) :=
    ((phase_cont η).mul (((transport_cont U H i j).comp
      (continuous_const.mul continuous_id)).mul continuous_const)).integrableOn_Ioc
  simp_rw [bulk_entry_rescale U H hn hb,mul_sum]
  rw [integral_finset_sum _ (fun j _ => m j)]
  exact sum_congr rfl fun j _ => by rw [←integral_mul_const]; simp_rw [mul_assoc]

/-- Bound the integrated vector by any integrable majorant of the
instantaneous error. No factor depending on the number of rows occurs. -/
theorem bulk_residual_integral (U : Mat) (H : Quad) (hn : 0<n) {B : ℝ} (hb : 0≤B)
    (η : ℝ) (v : J → ℂ) {f : ℝ → ℂ}
    (i : IntegrableOn (fun a => portPhase η a*f a) (Set.Ioc (0:ℝ) B))
    {b : ℝ → ℝ} (ib : IntegrableOn b (Set.Ioc (0:ℝ) B))
    (e : ∀ᵐ a ∂volume.restrict (Set.Ioc (0:ℝ) B),
      cLength (packetResidual (transportedHessian U H (n*a)) (f a) v)≤b a) :
    cLength (packetResidual (bulkHessian U H B (η/n))
      (∫ a in Set.Ioc (0:ℝ) B,portPhase η a*f a) v)≤∫ a in Set.Ioc (0:ℝ) B,b a := by
  let F := fun a => portPhase η a • packetResidual (transportedHessian U H (n*a)) (f a) v
  have g (j : J) := (bulk_row_cont U H η v j).integrableOn_Ioc (a := 0) (b := B) (μ := volume)
  have r (j : J) := i.integrable.mul_const (v j)
  have eq (j : J) : (fun a => F a j)=fun a =>
      portPhase η a*(∑ k,transportedHessian U H (n*a) j k*v k)-portPhase η a*f a*v j := by
    funext a
    simp only [F,Pi.smul_apply,smul_eq_mul,packetResidual,mul_sub,mul_assoc]
  have q : packetResidual (bulkHessian U H B (η/n))
      (∫ a in Set.Ioc (0:ℝ) B,portPhase η a*f a) v=
      fun j => ∫ a in Set.Ioc (0:ℝ) B,F a j := by
    funext j
    rw [packetResidual,bulk_row_integral U H hn hb,eq,integral_sub (g j) (r j),integral_mul_const]
  rw [q]
  apply length_integral_le (f := F) (fun j => by rw [eq]; exact (g j).sub (r j)) ib
  exact e.mono fun a h => by simpa only [F,coeff_smul,port_phase_unit,one_mul] using h

end
end SlabHeat3D
