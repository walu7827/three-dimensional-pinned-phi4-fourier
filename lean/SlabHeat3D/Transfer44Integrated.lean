import SlabHeat3D.Transfer44Time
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
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem transfer44_integrated (hl : 0<ℓ) (hb : 0≤B) {A : ∀ n,Sqₙ n} {K : ℝ}
    (h : translates44 A K) (η : ℝ) {L : ℝ} (l : 0≤L) :
    Tendsto (fun n => positionLong44 (W n) ν (ε n) (A n) L (B*n) (η/n)) atTop (𝓝 0) := by
  let f := fun n (t : ℝ) => scaledRead44 (W n) ν (ε n) (A n) (n*t)
  have c (n) : Continuous (f n) :=
    (scaledRead44_cont p (a n) (s n) _).comp (continuous_const.mul continuous_id)
  have pos : ∀ᶠ n in atTop,0<ε n := by
    filter_upwards [scale.eventually (lt_mem_nhds hl)] with n w
    exact (a n).lt_of_ne fun e => by simp [←e] at w
  obtain ⟨_,_,_,b⟩ := h.2 1 zero_lt_one
  have bound : ∀ᶠ n in atTop,∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),‖f n t‖≤positionCost44 ν K := by
    filter_upwards [b,pos] with n v g
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (show 0≤f n t from size44_nonneg _)]
    exact transfer44_bound p (a n) (s n) g h.1 (row_frame_pair v.first)
      (mul_nonneg (Nat.cast_nonneg _) ht.1.le)
  have lim := tendsto_integral_filter_of_dominated_convergence (F:=f) (f:=fun _ => (0:ℝ))
    (fun _ => positionCost44 ν K) (Eventually.of_forall fun n => (c n).aestronglyMeasurable)
    bound (integrable_const _) (transfer44_point p a s scale hd aspect hl h B)
  rw [integral_zero] at lim
  have t := scale.mul lim
  rw [mul_zero] at t
  exact squeeze_zero' (Eventually.of_forall fun _ => size44_nonneg _)
    (pos.mono fun n g => transfer44_time p (a n) (s n) g (A n) l hb (η/n)) t

end
end SlabHeat3D.EulerSum
