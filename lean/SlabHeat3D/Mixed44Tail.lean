import SlabHeat3D.Mixed44Integrated
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

def RemainingTail44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η L : ℝ,0≤L →
    size44 (remainingTrace44 (W n s) ν (ε n) (F n (W n s) (η/n)) L (B*n) (η/n))≤C) ∧
  ∀ η L : ℝ,0≤L → Tendsto (fun n => if s : 3*ε n<ν^4 then
    size44 (remainingTrace44 (W n s) ν (ε n) (F n (W n s) (η/n)) L (B*n) (η/n))
    else 0) atTop (𝓝 0)

include scale
theorem mixed44_tail (hl : 0<ℓ) (hm : Tendsto m atTop atTop) {B : ℝ} (hb : 0<B)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) (u : RemainingBounds44 p a B F)
    (approx : ∀ (x : ℕ → ℝ) (b : ∀ n,0≤x n) (s : ∀ n,3*x n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) →
      ∀ η : ℝ,∃ H,translates44 (fun n =>
        F n (hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)) (η/n)) H) :
    RemainingTail44 p a B F := by
  refine ⟨u.1,fun η L l => ?_⟩
  have z := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at z
  have small := z.eventually_lt_const (pow_pos p 4)
  let x := fun n => if 3*ε n<ν^4 then ε n else 0
  have b (n) : 0≤x n := by unfold x; split; exact a n; exact le_rfl
  have s (n) : 3*x n<ν^4 := by unfold x; split; assumption; rw [mul_zero]; positivity
  have v : Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [x,h])
  obtain ⟨_,w⟩ := approx x b s v η
  have d := mixed44_integrated p b s v hl hm hb.le l w η
  have t := (u.2 η L l).add d
  rw [add_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [small] with n h
    rw [dif_pos h]
    exact size44_nonneg _
  filter_upwards [small] with n h
  have eqn (y z : ℝ) (hy : 0≤y) (hz : 0≤z) (sy : 3*y<ν^4) (sz : 3*z<ν^4)
      (g : y=z) : hartreeEnergyRoot n (m n) p zero_le_one hy sy=
        hartreeEnergyRoot n (m n) p zero_le_one hz sz := by subst z; rfl
  rw [dif_pos h,dif_pos h,eqn _ _ (b n) (a n) (s n) h (if_pos h),show x n=ε n from if_pos h]
  exact size44_compare _ _

variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem r14_125_remaining_face (hb : 0<B) (hl : 0<ℓ) :
    RemainingTail44 (m:=m) p a B (fun _ V ξ => Matrix.of (faceHessian V ξ)) := by
  have hm := clock_transverse_growth hd m aspect
  apply mixed44_tail p a scale hl hm hb _ (r14_126_bounds_face p a scale hb)
  intro x b s v η
  exact ⟨3,transfer44_face p b s v hl hm η⟩

theorem r14_125_remaining_packet (hb : 0<B) (hl : 0<ℓ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    RemainingTail44 (m:=m) p a B (fun n V ξ => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ)) := by
  apply mixed44_tail p a scale hl (clock_transverse_growth hd m aspect) hb _
    (r14_126_bounds_packet p a scale hd hb aspect g hg f hf)
  intro x y s v η
  obtain ⟨H,r⟩ := transfer44_bulk p y s v hd hb.le aspect g hg f hf
  exact ⟨H,r η⟩

end
end SlabHeat3D.EulerSum
