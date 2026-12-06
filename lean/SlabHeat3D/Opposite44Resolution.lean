import SlabHeat3D.Opposite44Overlap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Ω" => PacketIndex n M × WaveCircle

local notation "μ" => packetMeasure n M
local notation "Vol" => slabVolume n M
variable {u : Fin (n+1) → ℂ}

theorem opposite44_row (hu : cMass u=1) (x y : J → ℂ) :
    (∫ q,packetRow u x q*conj (packetRow u y q) ∂μ)=∑ j,x j*conj (y j) := by
  have i (a b : J) : Integrable (fun q : Ω =>
      (x a*conj (y b))*(slabPacket u q a*conj (slabPacket u q b))) μ :=
    ((packet_mem (p:=2) ((packet_continuous u a).mul
      (Complex.continuous_conj.comp (packet_continuous u b)))).integrable (by norm_num)).const_mul _
  simp only [packetRow,map_sum,map_mul,sum_mul_sum,
    mul_mul_mul_comm (x _) (slabPacket _ _ _) (conj (y _))]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => i a b)]
  simp_rw [integral_const_mul,slab_packet_identity hu]
  simp [mul_ite]

/-- Absolute diagonal average in (94). It already takes the supremum
over the phases in (96), before the frame integral. -/
def diagonalMean44 (A B : Mat) :=
  (∑ i,‖∑ j,A i j*conj (B i j)‖)/Vol

theorem opposite44_resolution (hu : cMass u=1) (A B : Mat) :
    diagonalMean44 A B≤∫ q,∑ s,overlap44
      (fun i => packetRow u (A i) (frameLabel n M q s))
      (fun i => packetRow u (B i) (frameLabel n M q s)) ∂frameLaw := by
  let f := fun i q => ‖packetRow u (A i) q‖*‖packetRow u (B i) q‖
  have c (i) : Continuous (f i) := (packet_row_cont u _).norm.mul (packet_row_cont u _).norm
  have a := (frame_average_integral (continuous_finset_sum Finset.univ (fun i _ => c i))).2
  unfold overlap44
  rw [a,smul_eq_mul,one_div,inv_mul_eq_div,integral_finset_sum (f:=f) Finset.univ
    (fun i _ => (c i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  apply sum_le_sum
  intro i _
  rw [←opposite44_row hu]
  exact (norm_integral_le_integral_norm _).trans_eq
    (by simp only [f,norm_mul,RCLike.norm_conj])

end
end SlabHeat3D.EulerSum
