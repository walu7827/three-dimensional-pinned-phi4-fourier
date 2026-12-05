import SlabHeat3D.PacketSynthesis
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle
local notation "μ" => packetMeasure n M
variable {u : Fin (n+1) → ℂ}

variable {f : PacketIndex n M × WaveCircle → ℂ}

/-- R12 §5 before the transpose and slab mirror projections. The
input f is the array of cell averages, with no conjugation on f. -/
def packetMatrix (u : N → ℂ) (f : Ω → ℂ) (a b : J) :=
  packetSynthesis u (fun z => f z*conj (slabPacket u z b)) a

theorem packet_column_mem (hf : MemLp f 2 μ) (u : N → ℂ) (b : J) :
    MemLp (fun z => f z*conj (slabPacket u z b)) 2 μ :=
  (packet_mem (p:=∞) (Complex.continuous_conj.comp (packet_continuous u b))).mul' hf

theorem packet_entry_integrable (hf : MemLp f 2 μ) (u : N → ℂ) (a b : J) :
    Integrable (fun z => slabPacket u z a*(f z*conj (slabPacket u z b))) μ :=
  (packet_mem (p:=2) (packet_continuous u a)).integrable_mul (packet_column_mem hf u b)

theorem packet_matrix_hs (hu : cMass u=1) (hf : MemLp f 2 μ) :
    (∑ a,cMass (packetMatrix u f a))≤∫ z,‖f z‖^2 ∂μ := by
  have i (b : J) := (memLp_two_iff_integrable_sq_norm
    (packet_column_mem hf u b).aestronglyMeasurable).mp (packet_column_mem hf u b)
  unfold cMass
  rw [sum_comm]
  apply (sum_le_sum fun b _ => packet_synthesis_bound hu (packet_column_mem hf u b)).trans
  rw [←integral_finset_sum _ (fun b _ => i b)]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [norm_mul,RCLike.norm_conj,mul_pow,←mul_sum]
  rw [show (∑ b,‖slabPacket u z b‖^2)=1 from packet_unit hu z,mul_one]

theorem packet_matrix_pair (hf : MemLp f 2 μ) (u : N → ℂ) (x y : J → ℂ) :
    cPair (packetMatrix u f) x y=
      ∫ z,packetRow u x z*(f z*conj (packetRow u (fun a => conj (y a)) z)) ∂μ := by
  have i (b : J) : Integrable (fun z => packetRow u x z*(f z*conj (slabPacket u z b))) μ :=
    (packet_mem (p:=2) (packet_row_cont u x)).integrable_mul (packet_column_mem hf u b)
  have e (z : Ω) : packetRow u x z*(f z*conj (packetRow u (fun a => conj (y a)) z))=
      ∑ b,packetRow u x z*(f z*conj (slabPacket u z b))*y b := by
    simp only [packetRow,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun b _ => (i b).mul_const (y b)),cPair,sum_comm]
  apply sum_congr rfl
  intro b _
  rw [integral_mul_const,←sum_mul,←packet_synthesis_pair (packet_column_mem hf u b)]
  rfl

theorem packet_matrix_bound (hu : cMass u=1) {G : ℝ} (gp : 0≤G)
    (hf : MemLp f 2 μ) (bound : ∀ᵐ z ∂μ,‖f z‖≤G) : PairBound (packetMatrix u f) G := by
  intro x y
  let v := packetRow u (fun a => conj (y a))
  have hv := packet_row_cont u (fun a => conj (y a))
  have m : MemLp (fun z => f z*conj (v z)) 2 μ :=
    (packet_mem (p:=∞) (Complex.continuous_conj.comp hv)).mul' hf
  have h : (∫ z,‖f z*conj (v z)‖^2 ∂μ)≤G^2*cMass y := by
    have i := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
    have j := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp (packet_mem hv)
    have a : (∫ z,‖v z‖^2 ∂μ)=cMass y := by
      unfold v; rw [packet_parseval hu]; simp [cMass]
    rw [←a,←integral_const_mul]
    apply integral_mono_ae i (j.const_mul _)
    filter_upwards [bound] with z hz
    simp only [norm_mul,RCLike.norm_conj,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
  rw [packet_matrix_pair hf]
  apply (packet_cauchy (packet_mem (packet_row_cont u x)) m).trans
  rw [packet_parseval hu]
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul (sq_nonneg G),Real.sqrt_sq gp,cLength,cLength]
  ring

end
end SlabHeat3D
