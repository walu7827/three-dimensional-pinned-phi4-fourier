import SlabHeat3D.FacePacketTransfer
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

variable {ι : Type*} [Fintype ι]

theorem residual_scale (A : ι → ι → ℂ) (f c : ℂ) (v : ι → ℂ) :
    packetResidual A f (c • v)=c • packetResidual A f v := by
  funext i
  simp only [packetResidual,Pi.smul_apply,smul_eq_mul,mul_left_comm (A _ _) c,
    ←mul_sum,mul_sub,mul_left_comm f c]

/-- Transfer the vector error across a change of packet. The full
finite translation matrix has one bound independent of the board. -/
theorem residual_close {I : ℕ → Type*} [∀ n,Fintype (I n)]
    {A : ∀ n,I n → I n → ℂ} {C : ℝ}
    (h : ∀ᶠ n in atTop,∀ v,cLength (fun i => ∑ j,A n i j*v j)≤C*cLength v)
    (f : ℂ) {v w : ∀ n,I n → ℂ}
    (d : Tendsto (fun n => cLength (v n-w n)) atTop (𝓝 0)) :
    Tendsto (fun n => cLength (packetResidual (A n) f (v n))) atTop (𝓝 0) ↔
    Tendsto (fun n => cLength (packetResidual (A n) f (w n))) atTop (𝓝 0) := by
  have e : Tendsto (fun n => cLength (packetResidual (A n) f (v n))-
      cLength (packetResidual (A n) f (w n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := d.const_mul (C+‖f‖)
    rw [mul_zero] at t
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs]
    apply (packet_length_difference _ _).trans
    let u := v n-w n
    have eq : packetResidual (A n) f (v n)-packetResidual (A n) f (w n)=
        (fun i => ∑ j,A n i j*u j)-f • u := by
      funext i
      simp only [packetResidual,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
      ring
    rw [eq,add_mul]
    exact (coeff_sub _ _).trans (add_le_add (hn u) (coeff_smul _ _).le)
  constructor
  · intro t
    simpa only [sub_sub_cancel,sub_zero] using t.sub e
  · intro t
    simpa only [sub_add_cancel,zero_add] using e.add t

end
end SlabHeat3D
