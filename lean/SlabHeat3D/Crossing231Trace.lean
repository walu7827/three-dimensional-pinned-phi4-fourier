import SlabHeat3D.Crossing230Frame
import SlabHeat3D.FrameHSPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle
local notation "μ" => packetMeasure n M
local notation "A" => J → J → ℂ
variable {u : Fin (n+1) → ℂ}

/-- Frame integrand for a volume test B. The first slot contains
the full time-truncated covariance. -/
def test231 (B H : A) (u : N → ℂ) (z : Ω) :=
  cPair B (fun i => packetRow u (H i) z) (fun j => conj (slabPacket u z j))

theorem test_cont231 (B H : A) (u : N → ℂ) : Continuous (test231 B H u) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((packet_row_cont u (H i)).mul continuous_const).mul
      (Complex.continuous_conj.comp (packet_continuous u j))

private theorem row231 (hu : cMass u=1) (v : J → ℂ) (j : J) :
    (∫ z,packetRow u v z*conj (slabPacket u z j) ∂μ)=v j := by
  have i (k : J) : Integrable (fun z : Ω =>
      v k*(slabPacket u z k*conj (slabPacket u z j))) μ :=
    ((packet_mem (p:=2) ((packet_continuous u k).mul
      (Complex.continuous_conj.comp (packet_continuous u j)))).integrable (by norm_num)).const_mul _
  simp only [packetRow,sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun k _ => i k)]
  simp [integral_const_mul,slab_packet_identity hu]

/-- R25 (231) before the limiting argument. The reversal on both
velocity slots, factor 1/2 and (n+1)M² are all retained. -/
theorem trace231 (hu : cMass u=1) (B : A)
    (V : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) :
    reversedQuadraticTrace (bracket230 V t) B =
      (1/2:ℂ)*(∫ q,∑ s,test231 B (covariance230 V t) u (frameLabel n M q s) ∂frameLaw) := by
  let H := covariance230 V t
  rw [(frame_average_integral (test_cont231 B H u)).2,reversedQuadraticTrace]
  have i (j k : J) : Integrable (fun z : Ω =>
      packetRow u (H j) z*B j k*conj (slabPacket u z k)) μ :=
    (packet_mem (p:=2) (((packet_row_cont u (H j)).mul continuous_const).mul
      (Complex.continuous_conj.comp (packet_continuous u k)))).integrable (by norm_num)
  unfold test231 cPair
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => i j k))]
  congr 2
  refine sum_congr rfl (fun j _ => ?_)
  rw [integral_finset_sum _ (fun k _ => i j k)]
  refine sum_congr rfl (fun k _ => ?_)
  simp_rw [mul_right_comm (packetRow u (H j) _) (B j k) _,integral_mul_const,row231 hu]
  rfl

end
end SlabHeat3D
