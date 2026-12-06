import SlabHeat3D.SourceTraceFrame
import SlabHeat3D.SourceFrameLimit
import SlabHeat3D.BackwardSource
import SlabHeat3D.MovingCellSample
import SlabHeat3D.PacketOverlapLimit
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

def sampledSource (u : N → ℂ) (A : J → J → ℂ) (f : PacketPoint → ℂ) (q : FrameSpace) :=
  ∑ s,packetSample f (frameLabel n M q s)*conj (packetOverlap u A (frameLabel n M q (!s)))

def sampledImpact (n M : ℕ) [NeZero M] (f : PacketPoint → ℂ) (F : PacketPoint → Bool → ℂ)
    (q : FrameSpace) :=
  ∑ s,packetSample f (frameLabel n M q s)*F (framePoint q) (!s)

variable {f : PacketPoint → ℂ} {G : ℝ} (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤G)

theorem sampled_source_measurable (u : N → ℂ) (A : J → J → ℂ) (c : Continuous f) :
    Measurable (sampledSource u A f) :=
  Finset.measurable_sum _ fun s _ =>
    ((packet_sample_cont c).measurable.comp (source_label_measurable s)).mul
      ((Complex.continuous_conj.comp (packet_overlap_cont u A)).measurable.comp
        (source_label_measurable (!s)))

theorem sampled_impact_measurable {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ) (c : Continuous f) :
    Measurable (sampledImpact n M f (faceImpactSymbol ν ℓ η ℓ)) :=
  Finset.measurable_sum _ fun s _ =>
    ((packet_sample_cont c).measurable.comp (source_label_measurable s)).mul
      (source_symbol_measurable hν ℓ η (!s))

include b

private theorem sum_bound (q : FrameSpace) (a : Bool → ℂ) (ha : ∀ s,‖a s‖≤1/2) :
    ‖∑ s,packetSample f (frameLabel n M q s)*a s‖≤G := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => G*(1/2)) ?_).trans_eq (by
    rw [Fintype.sum_bool]; ring))
  intro s _
  rw [norm_mul]
  have h := packet_sample_bound b (frameLabel n M q s)
  exact mul_le_mul h (ha s) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem sampled_impact_bound {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ) (q : FrameSpace) :
    ‖sampledImpact n M f (faceImpactSymbol ν ℓ η ℓ) q‖≤G :=
  sum_bound b q _ fun _ => face_impact_bound hν _ _ _ _ _

theorem sampled_source_bound {u : N → ℂ} (hu : cMass u=1) {A : J → J → ℂ}
    (ha : PairBound A (1/2)) (q : FrameSpace) : ‖sampledSource u A f q‖≤G := by
  apply sum_bound b
  intro s
  rw [Complex.norm_conj]
  let z := frameLabel n M q (!s)
  have h := packet_overlap_error hu A z 0
  simp only [map_zero,sub_zero,zero_mul] at h
  refine h.trans ((packet_action_bound ha (slabPacket u z)).trans_eq ?_)
  rw [cLength,packet_unit hu,Real.sqrt_one,mul_one]

theorem sampled_trace_error {u : N → ℂ} (hu : cMass u=1) (A : J → J → ℂ)
    (F : PacketPoint → Bool → ℂ) {δ : ℝ} (hd : 0<δ) (q : FrameSpace) :
    ‖sampledSource u A f q-sampledImpact n M f F q‖≤
      2*δ+G^2/δ*sourceFrameError u A F q := by
  let D := fun s => packetResidual A (F (framePoint q) s) (slabPacket u (frameLabel n M q s))
  unfold sampledSource sampledImpact
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun s => δ+G^2/δ*cMass (D (!s))) ?_).trans_eq ?_)
  · intro s _
    let z := frameLabel n M q (!s)
    have h : ‖conj (packetOverlap u A z)-F (framePoint q) (!s)‖≤cLength (D (!s)) := by
      rw [←Complex.norm_conj,map_sub,starRingEnd_self_apply]
      exact packet_overlap_error hu A z _
    rw [←mul_sub,norm_mul]
    have v := packet_sample_bound b (frameLabel n M q s)
    refine (mul_le_mul v h (norm_nonneg _) ((norm_nonneg _).trans v)).trans ?_
    dsimp only
    rw [←c_length_sq,div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ hd]
    nlinarith only [sq_nonneg (δ-G*cLength (D (!s))),sq_nonneg δ,sq_nonneg (G*cLength (D (!s)))]
  · simp only [sourceFrameError,Fintype.sum_bool,Bool.not_true,Bool.not_false,D]
    ring

end
end SlabHeat3D
