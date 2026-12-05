import SlabHeat3D.BareCutComparison
import SlabHeat3D.RayShortReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

open scoped SchwartzMap
local notation "Sites" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Sites n))
variable {B η : ℝ} {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

/-- Fixed frequency. For each sufficiently large real cutoff one first
takes the size limit at fixed approximation, then removes that
approximation. The collision class is chosen before all these limits. -/
def BareDiagonalReturn (B η : ℝ) (F : ∀ n,Matrix (Sites n) (Sites n) ℝ → Matrix (E n) (E n) ℂ)
    (f : Fn) (g : 𝓢(ℝ,ℂ)) : Prop :=
  ∃ z : H,BarePositionAction ν p f z ∧
    ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,BareCutComparison p he B L η F f z g δ

theorem bare_diagonal_return (hb : 0≤B) {F : ∀ n,Matrix (Sites n) (Sites n) ℝ → Matrix (E n) (E n) ℂ} {f : Fn}
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {C : ℝ} (b : BarePositionRead ν p C f)
    (a : ∀ L : ℝ,0≤L → RayShortReturn p he B L η F (branchMatrix f)) :
    BareDiagonalReturn p he B η F f g := by
  obtain ⟨u,z,w,v⟩ := b
  refine ⟨z,w,?_⟩
  intro δ hp
  have t := ((bare_position_rate C ‖u.toLp _‖).const_mul (Real.sqrt 2)).const_mul
    (shortSourceCost ν B)
  rw [mul_zero,mul_zero] at t
  filter_upwards [eventually_ge_atTop (0:ℝ),t.eventually (gt_mem_nhds hp)] with L hl ht
  obtain ⟨d,e⟩ := v (shiftSpan B L) (shift_span_eventually hb hl).1
  refine bare_cut_comparison p he hb g hg (a L hl) d ?_
  by_cases h : B=0
  · simpa [h,shortSourceCost] using hp
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)) (short_source_cost_nonneg _ _)).trans_lt
      (by simpa only [shiftSpan,if_neg h] using ht)

variable {ℓ : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- R13 (115), diagonal replacement inside the actual source for F_boundary. -/
theorem face_diagonal_return (hl : 0<ℓ) (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    BareDiagonalReturn (m:=m) p he B η (fun n U => faceHessian U (η/n))
      (fun x => faceImpactSymbol ν ℓ η ℓ x true) g := by
  obtain ⟨_,_,a,_⟩ := bare_physical_position p
  exact bare_diagonal_return p he hb g hg (a ℓ η)
    (fun _ l => (face_ray_return p he scale hm hl hb l η).1)

/-- R13 (115), the same replacement for the propagated bulk packet F_g. -/
theorem packet_diagonal_return (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    BareDiagonalReturn (m:=m) p he B η
      (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n))
      (reflectedBulkSymbol ν B η f) g := by
  obtain ⟨_,_,_,a⟩ := bare_physical_position p
  exact bare_diagonal_return p he hb g hg (a B hb η f)
    (fun _ l => (packet_ray_return p he scale hm hb l η g hg f hf).1)

end
end SlabHeat3D
