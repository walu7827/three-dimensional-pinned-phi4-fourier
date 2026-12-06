import SlabHeat3D.Error152Total
import SlabHeat3D.Force152Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ} (hl : 0<ℓ)

local notation "Quadₙ" => fun n => Jₙ n → Jₙ n → ℂ

def highFamily152 (B : ℝ) : ∀ n,3*ε n<ν^4 → ℝ → Quadₙ n → ℂ :=
  fun n s η => highRead152 p (a n) s (B*n) (η/n)

variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hl hd aspect
theorem weightedHigh152 (hb : 0<B) : WeightedRead152 (m:=m) p a (highFamily152 p a B) := by
  refine ⟨fun n s hn η => highRead152_mix p (a n) s hn (by positivity : 0≤B*n) (η/n),?_⟩
  intro F input d k h b ib w iw bw
  let f := boardRead152 p a (highFamily152 p a B) F
  let K := forceCost152 ν B d (|ℓ|+1)
  have kp : 0≤K := by
    have := cost152_nonneg ν d
    unfold K forceCost152
    positivity
  obtain ⟨E,C,ep,_,c,bound⟩ := innerHarmonic148 ν K B D p kp hb.le hd
  have e : ∀ᶠ n : ℕ in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤C ∧
      ∀ r,1≤r → r≤B*n → ‖f n η‖≤C*rate42 n (ε n) (η/n) r := by
    filter_upwards [fourth_boards p a scale,positive152 a scale hl,h,aspect,
      (flight_coupling_limits a scale).1.eventually_le_const ep,
      scale.eventually_le_const (show ℓ < |ℓ|+1 by linarith [le_abs_self ℓ])] with n j hp g ar sm size
    have z : f n=(fun η => highRead152 p (a n) j.1 (B*n) (η/n) (F n (W n j.1) η)) :=
      funext fun _ => dif_pos j.1
    rw [z]
    refine ⟨highRead152_meas p (a n) j.1 j.2 (by positivity : 0≤B*n) (input n j.1),fun η => ?_⟩
    have t := forceRows152_board p (a n) j.1 hp (A:=Matrix.of (F n (W n j.1) η))
      hb.le k (g j.1 η) size (η/n)
    dsimp only [highRead152]
    rw [←source_read_smul,forceTensor152 p (a n) j.1]
    exact bound n (m n) (ε n) (η/n) (a n) sm j.1 _ j.2 ar t.1 t.2
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    fixed42_limit (flight_coupling_limits a scale).1 hb C η (e.mono fun _ j => (j.2 η).2)
  obtain ⟨i,r⟩ := weighted42_limit (f:=f) iw ib bw c
    (e.mono fun _ j => ⟨j.1,fun η => (j.2 η).1.trans (le_mul_of_one_le_right c (by simp [abs_nonneg]))⟩) t
  exact fades128_of_norm i r

end
end SlabHeat3D.EulerSum
