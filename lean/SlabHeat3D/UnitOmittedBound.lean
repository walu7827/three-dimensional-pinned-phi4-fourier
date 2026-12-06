import SlabHeat3D.OmittedLimits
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
local notation "D₀" => timeSize T w
local notation "r" => sourceRate c C

/-- Frequency integrand of the omitted signed sum in R21 (186).
Subtract the retained sum before taking the integral. -/
def omittedFrequency (b : ℝ → ℂ) (x : ℝ → ComplexSlots J 2) (p : ℕ) (η : ℝ) :=
  b η*(appellStart hν hg he (η/n) hs R w (x η) T-
    retainedRead hν hg he hs (η/n) T R w (x η) p)

include hn in
theorem unit_omitted_bound (hb : 0<B) (control : LayerControl U D c)
    (a : SourceSchedule R w D (m+1)) (d : SourceDegreeBudget ν g ε C (m+1))
    (hc : 0≤c) (cp : 0≤C) (hp : 1≤H) (scale : ε*Real.sqrt n≤H) {p : ℕ} (le : p≤m)
    (unit : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),‖w t‖≤1) {L G : ℝ}
    {b : ℝ → ℂ} (ib : Integrable b) (mass : (∫ η,‖b η‖)≤L)
    (kernel : ∀ t,B≤t → (∫ η : ℝ,portPhase η t*b η)=0)
    {s : Set ℝ} {v : ℝ → ComplexSlots J 2}
    (ms : MeasurableSet s) (nonneg : ∀ t ∈ s,0≤t) (hv : ∀ i,IntegrableOn (fun t => v t i) s)
    (gp : 0≤G) (op : ∀ η (x : J → ℂ),
      cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x) :
    let f := omittedFrequency hν hg he hs B w b (frequencyInput n M s v) p
    Integrable f ∧ ‖∫ η,f η‖≤
      L*(Real.sqrt B*(Real.sqrt 2*G)*(13+Real.sqrt B))*omittedCost r H p n := by
  obtain ⟨i,e⟩ := omitted_frequency_bound hν hg he hn hs B w (by positivity)
    control a d hc cp hp scale le ib (x:=frequencyInput n M s v)
    (late_frequency_input hn ib kernel ms nonneg hv) (fun η => quadratic_matrix_size _ gp (op η))
  refine ⟨i,e.trans ?_⟩
  have pos := omitted_cost_nonneg r hp p n
  have ap := mark_integral_nonneg T w
  have dp : 0≤D₀ := Real.sqrt_nonneg _
  have bi : 0≤∫ η,‖b η‖ := integral_nonneg fun _ => norm_nonneg _
  rw [mul_assoc L]
  exact mul_le_mul mass (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (source_time_scale hb.le n) (by positivity))
      (unit_weight_mass hb hn a.mem unit) (by positivity) (by positivity)) pos)
    (by positivity) (bi.trans mass)

end
end SlabHeat3D
