import SlabHeat3D.PhysicalTailCosts
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (B ξ : ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
variable {c C D H : ℝ}
local notation "m" => windowCount n
local notation "R" => growingWindows B n
local notation "T" => B*(n:ℝ)
local notation "A₀" => markIntegral T w
local notation "D₀" => timeSize T w
local notation "h₀" => Real.sqrt (T/((n:ℝ)+1))
local notation "r" => sourceRate c C

def omittedCost (c H : ℝ) (p n : ℕ) :=
  3*(∑' i,growingMajorant c H (i+p))+lastRatio c H n

theorem omitted_cost_nonneg (c : ℝ) (hp : 1≤H) (p n : ℕ) : 0≤omittedCost c H p n :=
  add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ =>
    growing_majorant_nonneg c (zero_le_one.trans hp) _)) (Real.exp_pos _).le

theorem majorant_between (c : ℝ) (hp : 1≤H) {p q : ℕ} (le : p≤q) :
    (∑ i ∈ range q \ range p,growingMajorant c H i)≤∑' i,growingMajorant c H (i+p) := by
  have a := growing_majorant_summable c hp
  rw [sum_sdiff_eq_sub (range_mono le),sub_le_iff_le_add,add_comm,a.sum_add_tsum_nat_add]
  exact a.sum_le_tsum _ fun _ _ => growing_majorant_nonneg c (zero_le_one.trans hp) _

include hn in
/-- Only the sum with the terminal correction is bounded pointwise.
That correction has integral zero, not necessarily pointwise value zero. -/
theorem omitted_with_endpoint (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (m+1)) (d : SourceDegreeBudget ν g ε C (m+1))
    (hc : 0≤c) (cp : 0≤C) (hp : 1≤H) (scale : ε*Real.sqrt n≤H) {p : ℕ} (le : p≤m) :
    ‖appellStart hν hg he ξ hs R w K T-retainedRead hν hg he hs ξ T R w K p+
      terminalSum hν hg he ξ hs R w K T (m+1)‖≤
      h₀*layerSize K*(A₀+D₀/Real.sqrt n)*omittedCost r H p n := by
  have ap := mark_integral_nonneg T w
  have dp : 0≤D₀ := Real.sqrt_nonneg _
  have zp := layer_size_nonneg K
  rw [omitted_identity hν hg he hn hs ξ T R w K ht control a d le,omittedCost,mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => physical_signed_layer hν hg he hn hs B ξ w K ht
      control a d cp hp scale (mem_range.mp (Finset.mem_sdiff.mp hi).1))).trans
    rw [←mul_sum,←mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (majorant_between r hp le) (by norm_num)) (by positivity)
  · exact (physical_last_term hν hg he hs B ξ w K ht control a d hc cp hp scale hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ap)
        (by positivity)) (Real.exp_pos _).le)

include hn in
theorem omitted_frequency_bound (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (m+1)) (d : SourceDegreeBudget ν g ε C (m+1))
    (hc : 0≤c) (cp : 0≤C) (hp : 1≤H) (scale : ε*Real.sqrt n≤H) {p : ℕ} (le : p≤m)
    {b : ℝ → ℂ} (ib : Integrable b) {x : ℝ → ComplexSlots J 2}
    (h : ∀ i,LatePhaseZero b n T (fun η => x η i)) {z : ℝ} (size : ∀ η,layerSize (x η)≤z) :
    let f := fun η => b η*(appellStart hν hg he (η/n) hs R w (x η) T-
      retainedRead hν hg he hs (η/n) T R w (x η) p)
    Integrable f ∧ ‖∫ η,f η‖≤(∫ η,‖b η‖)*(h₀*z*(A₀+D₀/Real.sqrt n)*omittedCost r H p n) := by
  intro f
  have i : Integrable f := omitted_integrable hν hg he hn hs T R w ht control a d le h
  obtain ⟨j,q⟩ := terminal_sum_cancellation hν hg he hn hs R a.mem h (m+1)
  refine ⟨i,?_⟩
  rw [←add_zero (∫ η,f η),←q,←integral_add i j,←integral_mul_const]
  apply norm_integral_le_of_norm_le (ib.norm.mul_const _)
  filter_upwards with η
  dsimp only [f]
  rw [←mul_add,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (omitted_with_endpoint hν hg he hn hs B (η/n) w (x η) ht control a d hc cp hp scale le).trans
  have ap := mark_integral_nonneg T w
  have dp : 0≤D₀ := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (size η) (Real.sqrt_nonneg _)) (by positivity))
    (omitted_cost_nonneg _ hp _ _)

end
end SlabHeat3D
