import SlabHeat3D.QuadraticTransport
import SlabHeat3D.PhysicalRoundTrip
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

variable (U : Matrix (Site n M) (Site n M) ℝ)

/-- With the input index first in the real energy kernel, the row
action of the transported Hessian is exactly S* H S. -/
theorem transported_packet_action (H : J → J → ℂ) (t : ℝ) (v : J → ℂ) :
    (fun a => ∑ b,transportedHessian U H t a b*v b)=
      slabAdjoint U t (fun i => ∑ j,H i j*slabEvolution U t v j) := by
  funext a
  simp only [transportedHessian,cPair,energyColumn,slabAdjoint,slabEvolution,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun _ _ => by ring

variable {ν ε : ℝ} (p : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p (by norm_num : (0:ℝ)≤1) he hs

theorem returning_contract {t : ℝ} (ht : 0≤t) (v : J → ℂ) :
    cLength (slabAdjoint W t v)≤cLength v := by
  have h : (W).IsSymm := (physical_energy_root_posDef (n:=n) (M:=M) p
    (by norm_num : (0:ℝ)≤1) he hs).isHermitian.eq
  rw [slab_adjoint_turn W h,turn_length]
  exact (slab_evolution_contract p he hs ht (turnEnergy v)).trans_eq (turn_length v)

theorem transported_action_bound {H : J → J → ℂ} {C : ℝ} (cp : 0≤C)
    (h : ∀ v,cLength (fun i => ∑ j,H i j*v j)≤C*cLength v) {t : ℝ} (ht : 0≤t) (v : J → ℂ) :
    cLength (fun i => ∑ j,transportedHessian W H t i j*v j)≤C*cLength v := by
  rw [transported_packet_action]
  exact (returning_contract p he hs ht _).trans ((h _).trans
    (mul_le_mul_of_nonneg_left (slab_evolution_contract p he hs ht v) cp))

/-- Test at the endpoint before taking the adjoint return. The first
error is paid by contraction. The second is the original (49) error
times the absolute value of the endpoint reading. -/
theorem transported_return_error (H : J → J → ℂ) {t : ℝ} (ht : 0≤t)
    (v : J → ℂ) (f R : ℂ) :
    cLength (packetResidual (transportedHessian W H t) (R*f) v)≤
      cLength (packetResidual H f (slabEvolution W t v))+
      ‖f‖*cLength (slabAdjoint W t (slabEvolution W t v)-R • v) := by
  let w := slabEvolution W t v
  have e : packetResidual (transportedHessian W H t) (R*f) v=
      slabAdjoint W t (packetResidual H f w)+f • (slabAdjoint W t w-R • v) := by
    change (fun i => ∑ j,transportedHessian W H t i j*v j)-(R*f) • v=_
    rw [transported_packet_action]
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,slabAdjoint,packetResidual,
      w,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
    ring
  rw [e]
  exact (coeff_add _ _).trans (add_le_add (returning_contract p he hs ht _) (coeff_smul _ _).le)

end
end SlabHeat3D
