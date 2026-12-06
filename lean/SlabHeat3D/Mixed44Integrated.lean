import SlabHeat3D.Mixed44Time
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

theorem mixed44_integrated (hl : 0<ℓ) (hm : Tendsto m atTop atTop) {B L : ℝ}
    (b : 0≤B) (l : 0≤L) {A : ∀ n,Sqₙ n} {K : ℝ} (h : translates44 A K) (η : ℝ) :
    Tendsto (fun n => size44 (driftTrace44 (W n) ν (ε n) (A n) L (B*n) (η/n))) atTop (𝓝 0) := by
  have x := mixed44_average p a s scale hl hm h.move B
  have y := mixed44_average p a s scale hl hm (transfer44_inverse p a s scale) B
  have r := ((scale.mul_const (longRows44 ν K^4)).const_mul 9).mul (x.add y)
  rw [add_zero,mul_zero] at r
  refine squeeze_zero' (Eventually.of_forall fun _ => size44_nonneg _) ?_ r
  obtain ⟨_,_,_,v⟩ := h.2 1 zero_lt_one
  filter_upwards [v,scale.eventually (lt_mem_nhds hl)] with n w g
  have hp : 0<ε n := (a n).lt_of_ne fun e => by simp [←e] at g
  exact mixed44_drift p (a n) (s n) hp h.1 (row_frame_pair w.first) b l _

end
end SlabHeat3D.EulerSum
