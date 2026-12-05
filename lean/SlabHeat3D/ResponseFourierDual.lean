import SlabHeat3D.ResponseTransform
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)

def responseFourierDual (u : N → ℂ) (B η : ℝ) : H →L[ℂ] ℂ :=
  ∫ b in Ioc 0 (ℓ*B),portPhase (η/ℓ) b • responseRateDual (M:=M) (ℓ:=ℓ) p he s u b

include hn
theorem response_fourier_dual_apply (u : N → ℂ) (B η : ℝ) (f : H) :
    responseFourierDual (M:=M) (ℓ:=ℓ) p he s u B η f=
      responseTransform ℓ B η (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) f := by
  unfold responseFourierDual responseTransform
  rw [ContinuousLinearMap.integral_apply
    (((phase_cont (η/ℓ)).smul (response_rate_dual_cont p he s hn u)).integrableOn_Ioc)]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,response_rate_dual_apply p he s hn,
    response_velocity_pair p he s hn]

theorem response_fourier_dual_cont (u : N → ℂ) (B : ℝ) :
    Continuous (responseFourierDual (M:=M) (ℓ:=ℓ) p he s u B) := by
  let l := responseRateDual (M:=M) (ℓ:=ℓ) p he s u
  have c : Continuous l := response_rate_dual_cont p he s hn u
  unfold responseFourierDual
  exact continuous_of_dominated (fun η => ((phase_cont (η/ℓ)).smul c).aestronglyMeasurable)
    (fun η => ae_of_all _ fun b => by rw [norm_smul,port_phase_unit,one_mul])
    (c.integrableOn_Ioc.norm) (ae_of_all _ fun b => by unfold portPhase; fun_prop)

theorem response_fourier_dual_bound (hl : 0<ℓ) (hb : 0≤B) {u : N → ℂ} (hu : cMass u=1)
    (η : ℝ) (f : H) :
    ‖responseFourierDual (M:=M) (ℓ:=ℓ) p he s u B η f‖≤
      shortSourceCost ν B*(Real.sqrt 2*‖f‖) := by
  rw [response_fourier_dual_apply p he s hn,←response_transform_eq p he s hn hl hb]
  exact frequency_packet_bound p he s hn hb hu (fun _ => f) η

end
end SlabHeat3D
