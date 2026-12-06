import SlabHeat3D.Inner148Bound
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
variable {B : ℝ} {L : ℕ → ℝ} (lo : ∀ n,0≤L n) (hi : ∀ᶠ n in atTop,L n≤B*n)

variable {R : ℝ} (hd : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale lo hi hd aspect
theorem weightedInner148 (hb : 0<B)
      (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ)
      (input : ∀ n (s : 3*ε n<ν^4),∀ i j,Measurable (fun η => F n (W n s) η i j))
      (odd : ∀ n (s : 3*ε n<ν^4) η,ReturnInput (F n (W n s) η))
      {d : ℝ} (k : 0≤d)
      (h : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,PairBound (F n (W n s) η) d)
      {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
      {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
      Fades128 (fun n η => b n η*boardQuartic148 p a 2 L B F n η) := by
  let f := boardQuartic148 p a 2 L B F
  obtain ⟨E,C,ep,c,bound⟩ := r17_inner148 p hb hd k (by positivity : 0≤|ℓ|+1)
  have e : ∀ᶠ n : ℕ in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤C ∧
      ∀ r,1≤r → r≤B*n → ‖f n η‖≤C*rate42 n (ε n) (η/n) r := by
    filter_upwards [fourth_boards p a scale,hi,h,aspect,
      (flight_coupling_limits a scale).1.eventually_le_const ep,
      scale.eventually_le_const (show ℓ < |ℓ|+1 by linarith [le_abs_self ℓ])] with n j u g ar sm size
    have z : f n=(fun η => quarticRead148 2 (W n j.1) ν (ε n) (L n) (B*n) (η/n) (F n (W n j.1) η)) :=
      funext fun _ => dif_pos j.1
    rw [z]
    refine ⟨quarticMeas148 p (a n) j.1 2 j.2 (by positivity : 0≤B*n) (L n) (input n j.1),fun η => ?_⟩
    exact bound n (m n) (ε n) (a n) sm j.1 j.2 ar size _ (odd n j.1 η) (g j.1 η) _ _ (lo n) u
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    fixed42_limit (flight_coupling_limits a scale).1 hb C η (e.mono fun _ j => (j.2 η).2)
  obtain ⟨i,r⟩ := weighted42_limit (f:=f) iw ib bw c
    (e.mono fun _ j => ⟨j.1,fun η => (j.2 η).1.trans (le_mul_of_one_le_right c (by simp [abs_nonneg]))⟩) t
  exact fades128_of_norm i r

end
end SlabHeat3D.EulerSum
