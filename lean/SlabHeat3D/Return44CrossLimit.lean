import SlabHeat3D.Return44LongRows
import SlabHeat3D.Return44LongProjection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {ν : ℝ} (hν : 0<ν)

open scoped SchwartzMap
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤e n)
    {ℓ B A : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
    (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
local notation "W" => fun n (s : 3*e n<ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s
local notation "V" => fun n => slabVolume n (m n)

/-- Precisely the four cross pairs in (125) and the ordered tensor
needed in (127). The two same-site pairs are still separate. -/
def CrossTail44 (B : ℝ) (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
    Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ) : Prop :=
  (∃ D : ℝ,0≤D ∧ ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,∀ η L : ℝ,0≤L →
    let T := B*n
    let ξ := η/n
    let X := F n (W n s) ξ
    let b := D*(13*(1+L)^(-((1:ℝ)/13)))
    let Y := long44 (W n s) X L T ξ
    let H₀ := referenceGibbs (W n s)
    (Real.sqrt (V n))⁻¹*cLength Y≤b ∧
    (∀ u v,(Real.sqrt (V n))⁻¹*cLength (crossTrace44 (delta44 (W n s) ν (e n)) u v Y)≤
      b*gapCost44 ν*e n^2) ∧
    (L≤T → slabPower H₀ (energyAppellTensor (W n s) H₀ (integrated44 (W n s) X T ξ)-
      energyAppellTensor (W n s) H₀ (integrated44 (W n s) X L ξ))≤
      (Nat.factorial 4:ℝ)*((1+1/ν)^4*b)^2)) ∧
  ∀ (η L : ℝ),0≤L → ∀ u v,Tendsto (fun n => if s : 3*e n<ν^4 then
    (Real.sqrt (V n))⁻¹*cLength (crossTrace44 (delta44 (W n s) ν (e n)) u v
      (long44 (W n s) (F n (W n s) (η/n)) L (B*n) (η/n))) else 0) atTop (𝓝 0)

include scale ha aspect

theorem cross_tail44 (hb : 0≤B) (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
    Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ) {K : ℝ} (k : 0≤K)
    (bound : ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,∀ η : ℝ,PairBound (F n (W n s) (η/n)) K) :
    CrossTail44 (m:=m) hν a B F := by
  obtain ⟨E,C,ep,_,cp,h⟩ := slab_position_decay hν hb ha
  have z := (flight_coupling_limits a scale).1
  let D := longCost44 ν C (longRows44 ν K)
  have d : 0≤D := long_cost44_nonneg cp (long_rows44_nonneg _ _)
  have g : ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,∀ η L : ℝ,0≤L →
      let X := F n (W n s) (η/n)
      let Y := long44 (W n s) X L (B*n) (η/n)
      let b := D*(13*(1+L)^(-((1:ℝ)/13)))
      (Real.sqrt (V n))⁻¹*cLength Y≤b ∧
      ∀ u v,(Real.sqrt (V n))⁻¹*cLength (crossTrace44 (delta44 (W n s) ν (e n)) u v Y)≤
        b*gapCost44 ν*e n^2 := by
    filter_upwards [aspect,z.eventually_lt_const ep,bound] with n size small b
    obtain ⟨s,w⟩ := b
    refine ⟨s,fun η L l => ?_⟩
    have r := long44_bounds hν (a n) s _ cp (long_rows44_nonneg ν K) l
      (T:=B*n) (fun t ht => h n (m n) size (e n) (a n) small.le s t ht.1 ht.2)
      (long44_rows hν (a n) s k (w η)) (η/n)
    exact ⟨r.1,fun u v => (r.2 u v).trans_eq (by unfold D; ring)⟩
  constructor
  · refine ⟨D,d,?_⟩
    filter_upwards [g] with n w
    obtain ⟨s,r⟩ := w
    exact ⟨s,fun η L l => ⟨(r η L l).1,(r η L l).2,
      fun t => long44_harmonic hν (a n) s _ l t _ (r η L l).1⟩⟩
  intro η L l u v
  have lim := (z.pow 2).const_mul (D*(13*(1+L)^(-((1:ℝ)/13)))*gapCost44 ν)
  rw [zero_pow (by decide : 2≠0),mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [g] with n w
    obtain ⟨s,_⟩ := w
    rw [dif_pos s]
    exact mul_nonneg (by positivity) (coeff_nonneg _)
  · filter_upwards [g] with n w
    obtain ⟨s,r⟩ := w
    rw [dif_pos s]
    exact (r η L l).2 u v

theorem r14_125_cross_face (hb : 0<B) :
    CrossTail44 (m:=m) hν a B (fun _ V₀ ξ => Matrix.of (faceHessian V₀ ξ)) := by
  apply cross_tail44 hν a scale ha aspect hb.le _ (show (0:ℝ)≤1/2 by norm_num)
  have z := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at z
  filter_upwards [z.eventually_lt_const (by positivity : 0<ν^4)] with n s
  exact ⟨s,fun η => face_hessian_bound hν zero_le_one (a n) s (η/n)⟩

theorem r14_125_cross_packet (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    CrossTail44 (m:=m) hν a B (fun n V₀ ξ => Matrix.of
      (bulkHessian V₀ (packetHessian (wrappedWindow g n) f) B ξ)) := by
  obtain ⟨K,k,b,_⟩ := smooth_bulk_tail hν ha hb.le e m a scale aspect g hg f hf
  apply cross_tail44 hν a scale ha aspect hb.le _ k
  filter_upwards [b] with n w
  obtain ⟨s,r⟩ := w
  exact ⟨s,fun η => row_frame_pair (frame44_op (r η))⟩

end
end SlabHeat3D.EulerSum
