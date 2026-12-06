import SlabHeat3D.FrameMassIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

def normalizedHSPair (A B : J → J → ℂ) : ℂ :=
  (1/slabVolume n M) • (∑ i,∑ j,conj (A i j)*B i j)

def packetOverlap (u : N → ℂ) (A : J → J → ℂ) (v : Ω) :=
  ∑ i,conj (packetRow u (A i) v)*slabPacket u v i

theorem packet_overlap_cont (u : N → ℂ) (A : J → J → ℂ) : Continuous (packetOverlap u A) :=
  continuous_finset_sum _ (fun i _ =>
    (Complex.continuous_conj.comp (packet_row_cont u (A i))).mul (packet_continuous u i))

/-- R12 §5, HS pairing before projections. Only the polynomial matrix
is conjugated, and the packet coefficient remains complex linear. -/
theorem packet_hs_pair (u : N → ℂ) (A : J → J → ℂ) {f : Ω → ℂ} (hf : Continuous f) :
    normalizedHSPair A (packetMatrix u f)=
      ∫ q,∑ s,f (frameLabel n M q s)*packetOverlap u A (frameLabel n M q s) ∂frameLaw := by
  have t := (frame_average_integral (hf.mul (packet_overlap_cont u A))).2
  simp only [Pi.mul_apply] at t
  rw [t,normalizedHSPair]
  congr 1
  have h (i j : J) := (packet_entry_integrable (packet_mem hf) u i j).const_mul (conj (A i j))
  simp only [packetMatrix,packetSynthesis,←integral_const_mul]
  simp_rw [←integral_finset_sum Finset.univ (fun j _ => h _ j)]
  rw [←integral_finset_sum _ (fun i _ => integrable_finset_sum Finset.univ (fun j _ => h i j))]
  apply integral_congr_ae
  filter_upwards with v
  simp only [packetOverlap,packetRow,map_sum,map_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring

end
end SlabHeat3D
