import SlabHeat3D.ModePacketAction
import SlabHeat3D.SlabPolynomialBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

variable {ι : Type*} [Fintype ι]

theorem polynomial_packet_expand (P : ι → SlabMode) (u : N → ℂ) (q : Ω) (x : PacketPoint) (a : J) :
    packetRow u (slabQuantize P a) q-symbolPacket u q (slabSymbol P x) a=
      ∑ l,(packetRow u (modeMatrix (P l) a) q-symbolPacket u q (modeSymbol (P l) x) a) := by
  rw [sum_sub_distrib]
  simp only [packetRow,slab_quantize_action,symbolPacket,spatialLift,slabSymbol,sum_mul]
  rw [sum_comm (s:=Finset.univ (α:=Bool)),mul_sum]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}

/-- R6 immediately before (51). For each fixed matrix trigonometric
polynomial, the full row action approaches the limiting matrix applied
to the input polarization, in the norm of the original slab vector. -/
theorem polynomial_packet_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (s : Bool) (k : WaveCircle) (P : ι → SlabMode) :
    Tendsto (fun n => cLength (fun a =>
      packetRow (wrappedWindow g n) (slabQuantize P a) ((b n,p n,s),k)-
      symbolPacket (wrappedWindow g n) ((b n,p n,s),k) (slabSymbol P (X,k,y,z)) a))
      atTop (𝓝 0) := by
  have l := tendsto_finset_sum Finset.univ (fun i _ =>
    mode_packet_limit g hg hx hb hy hz s k (P i))
  rw [sum_const_zero] at l
  simp_rw [polynomial_packet_expand]
  apply squeeze_zero (fun _ => coeff_nonneg _) _ l
  intro n
  exact packet_sum_bound _ _

end
end SlabHeat3D
