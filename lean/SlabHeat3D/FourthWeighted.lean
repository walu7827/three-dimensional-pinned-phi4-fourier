import SlabHeat3D.FourthPart
import SlabHeat3D.FourthFrequency
import SlabHeat3D.FourthIntegral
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

local notation "C₀" => fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (a n) s

def boardFourth (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    fourthRead (W n s) (C₀ n s) ν (ε n) (B*n) (η/n) (F n (W n s) η)
  else 0

include p a scale in
theorem fourth_boards : ∀ᶠ n in atTop,3*ε n<ν^4 ∧ 0<n := by
  have t := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at t
  exact (t.eventually_lt_const (by positivity : 0<ν^4)).and (eventually_gt_atTop 0)

include scale in
theorem fourth_weighted {B : ℝ} (hb : 0≤B) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ)
    (input : ∀ n (s : 3*ε n<ν^4),
      (∀ i j,Measurable (fun η : ℝ => F n (W n s) (η/n) i j)) ∧
      ∀ η : ℝ,ReturnInput (F n (W n s) (η/n)))
    {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
    {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η)
    (t : Vanishes42 (board42 p a B (fun n V η => F n V (η/n))) b)
    (v : ReadBound44 p a B (fun n V ξ => Matrix.of (F n V ξ))) :
    Fades128 (fun n η => b n η*boardFourth p a B (fun n V η => F n V (η/n)) n η) := by
  let f := fun n η => fullRead44 p a B (fun n V ξ => Matrix.of (F n V ξ)) η n
  obtain ⟨⟨K,k,g⟩,lim⟩ := v
  have boards := fourth_boards p a scale
  have u : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤K*(1+|η|) := by
    filter_upwards [boards,g] with n h d
    refine ⟨?_,fun η => (d η).trans (le_mul_of_one_le_right k
      (le_add_of_nonneg_right (abs_nonneg η)))⟩
    simp only [f,fullRead44,dif_pos h.1]
    exact read44_measurable p (a n) h.1 (input n h.1).1 h.2 (by positivity)
  obtain ⟨i,j⟩ := weighted42_limit iw ib bw k u lim
  apply ((fades128_of_norm t.2.2.1 t.2.2.2).add (fades128_of_norm i j)).congr
  filter_upwards [boards] with n h
  intro η
  simp only [board42,f,fullRead44,boardFourth,dif_pos h.1,←mul_add]
  exact congrArg (b n η*·) (fourth_read_channels p (a n) h.1
    ((input n h.1).2 η) h.2 (by positivity)).symm

end
end SlabHeat3D.EulerSum
