import SlabHeat3D.FrameHSPair
import SlabHeat3D.BranchSymbolEnergy
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

theorem packet_overlap_error {u : N → ℂ} (hu : cMass u=1)
    (A : J → J → ℂ) (v : Ω) (c : ℂ) :
    ‖packetOverlap u A v-conj c‖≤
      cLength (fun i => packetRow u (A i) v-c*slabPacket u v i) := by
  have a : cLength (slabPacket u v)=1 := by rw [cLength,packet_unit hu,Real.sqrt_one]
  have t := coeff_pair_le (fun i => packetRow u (A i) v-c*slabPacket u v i) (slabPacket u v)
  rw [a,mul_one] at t
  have e : (∑ i,conj (slabPacket u v i)*slabPacket u v i)=(1:ℂ) := by
    have h := congrArg Complex.ofReal (packet_unit hu v)
    simpa only [cMass,Complex.ofReal_sum,Complex.ofReal_pow,←Complex.conj_mul',Complex.ofReal_one] using h
  simp only [map_sub,map_mul,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,e,mul_one] at t
  exact t

variable {ι : Type*} [Fintype ι] {a : PacketPoint → ℂ} {P : ι → SlabMode}

theorem polynomial_overlap_bound (P : ι → SlabMode) :
    ∃ C : ℝ,∀ n M : ℕ,∀ [NeZero M],∀ u : Fin (n+1) → ℂ,cMass u=1 →
      ∀ v : PacketIndex n M × WaveCircle,‖packetOverlap u (slabQuantize P) v‖≤C := by
  obtain ⟨C,_,h⟩ := slab_quantize_bound P
  refine ⟨C,?_⟩
  intro n M inst u hu v
  have t := h n M (slabPacket u v)
  rw [show cLength (slabPacket u v)=1 by rw [cLength,packet_unit hu,Real.sqrt_one],mul_one] at t
  have l := packet_overlap_error hu (slabQuantize P) v 0
  simp only [map_zero,sub_zero,zero_mul] at l
  exact l.trans t

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem polynomial_overlap_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (hp : ∀ x,x.1 ∈ Icc (0:ℝ) 1 → slabSymbol P x=branchMatrix a x) :
    ∀ᵐ q ∂frameLaw,∀ s,Tendsto (fun n => packetOverlap (wrappedWindow g n)
      (slabQuantize P) (frameLabel n (m n) q s)) atTop (𝓝 (conj (a (branchPoint s q.1 q.2)))) := by
  filter_upwards [frame_grid_limit hm] with q h
  intro s
  have t := polynomial_packet_limit g hg h.1 h.2.1 h.2.2.1 h.2.2.2 s q.1 P
  rw [hp _ (Ioo_subset_Icc_self h.1)] at t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [wrapped_unit g hg] with n hn
  apply (packet_overlap_error hn _ _ _).trans_eq
  congr 1
  funext i
  simp only [frameLabel,symbolPacket,spatialLift,branchMatrix,polar_symbol_action,slabPacket]
  cases s <;> simp [branchAmplitude,branchPoint] <;> ring

end
end SlabHeat3D
