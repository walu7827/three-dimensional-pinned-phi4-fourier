import SlabHeat3D.Return44Mean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
variable {R : ℝ}

open PacketTopology
open scoped SchwartzMap
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤e n)
    {ℓ B A : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
    (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
local notation "W" => fun n (s : 3*e n<ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s

/-- The original fixed outer interval and its contribution to the
fourth projection in (119). Both use the full source time B n. -/
def FixedWindow44 (B η L : ℝ)
    (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ →
      Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ) : Prop :=
  Tendsto (fun n => ∫ t in Ioc 0 L,integrand44 hν a B η F n t) atTop (𝓝 0) ∧
  Tendsto (fun n => if s : 3*e n<ν^4 then
    sourceRead ν 1 (e n) (B*n) (η/n)
      (energyAppellTensor (W n s) (referenceGibbs (W n s))
        (integrated44 (W n s) (F n (W n s)) L (η/n))) else 0) atTop (𝓝 0)

include scale

theorem fixedWindow44_projection (hb : 0≤B) (η L : ℝ)
    (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ →
      Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ)
    (lim : Tendsto (fun n => ∫ t in Ioc 0 L,integrand44 hν a B η F n t) atTop (𝓝 0)) :
    FixedWindow44 hν a B η L F := by
  have small := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at small
  refine ⟨lim,lim.congr' ?_⟩
  filter_upwards [small.eventually_lt_const (by positivity : 0<ν^4),eventually_gt_atTop 0] with n s hn
  rw [dif_pos s]
  exact (integrand44_read hν a hb η L F hn s).2

include ha aspect

/-- R14 (124) for the original face input, with fixed frequency and
outer cutoff. No mixed mean or covariance estimate is assumed. -/
theorem r14_124_face (hb : 0<B) (hl : 0<ℓ) (η L : ℝ) :
    FixedWindow44 (m:=m) hν a B η L (fun n V => Matrix.of (faceHessian V (η/n))) :=
  fixedWindow44_projection hν a scale hb.le η L _
    (face44_window_of_mean hν a scale hb hl (clock_transverse_growth ha m aspect)
      (r14_mean44 hν a scale ha aspect hb.le) η L)

/-- R14 (124) for the normalized packet and mirror-odd bulk symbol.
The cutoff L is fixed before taking the size limit. -/
theorem r14_124_packet (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (η L : ℝ) :
    FixedWindow44 (m:=m) hν a B η L (fun n V => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n))) :=
  fixedWindow44_projection hν a scale hb.le η L _
    (packet44_window_of_mean hν a scale hb ha aspect g hg f hf
      (r14_mean44 hν a scale ha aspect hb.le) η L)

end
end SlabHeat3D.EulerSum
