import SlabHeat3D.Crossing231Trace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {u : Fin (n+1) → ℂ} {K : ℝ}
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle
local notation "A" => J → J → ℂ
variable {B : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ} (b : PairBound B K)

def diagonal231 (B : A) (u : N → ℂ) (w : Ω) :=
  cPair B (slabPacket u w) (fun i => conj (slabPacket u w i))

private theorem unit231 (hu : cMass u=1) (w : Ω) :
    cLength (slabPacket u w)=1 ∧ cLength (fun i => conj (slabPacket u w i))=1 := by
  have h : cLength (slabPacket u w)=1 := by rw [cLength,packet_unit hu,Real.sqrt_one]
  refine ⟨h,?_⟩
  simpa only [cLength,cMass,Complex.norm_conj] using h

include b in
theorem test_bound231 (p : 0≤K) (hu : cMass u=1) {H : J → J → ℂ}
    (h : PairBound H (1/2)) (w : Ω) : ‖test231 B H u w‖≤K*(1/2) := by
  refine (b (fun i => packetRow u (H i) w) (fun i => conj (slabPacket u w i))).trans ?_
  rw [(unit231 hu w).2,mul_one]
  have v := packet_action_bound h (slabPacket u w)
  rw [(unit231 hu w).1,mul_one] at v
  exact mul_le_mul_of_nonneg_left v p

include b in
theorem test_error231 (hu : cMass u=1) (H : A) (w : Ω) (f : ℂ) :
    ‖test231 B H u w-f*diagonal231 B u w‖ ≤
      K*cLength (packetResidual H f (slabPacket u w)) := by
  have e : test231 B H u w-f*diagonal231 B u w =
      cPair B (packetResidual H f (slabPacket u w)) (fun i => conj (slabPacket u w i)) := by
    simp only [test231,diagonal231,cPair,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    unfold packetRow packetResidual
    ring
  rw [e]
  simpa only [(unit231 hu w).2,mul_one] using
    b (packetResidual H f (slabPacket u w)) (fun i => conj (slabPacket u w i))

end
end SlabHeat3D
