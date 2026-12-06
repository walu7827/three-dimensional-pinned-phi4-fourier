import SlabHeat3D.FrequencyInputs
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable {R : ℕ → ℝ} {w b : ℝ → ℂ} {D c C z : ℝ}

include hn in
/-- R21 (181) bounded with the explicit costs of (184). The
terminal sum integrates to zero before taking a norm. -/
theorem integrated_layer_bound (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (d : SourceDegreeBudget ν g ε C k)
    (hb : Integrable b) {K : ℝ → ComplexSlots J 2}
    (h : ∀ i,LatePhaseZero b n T (fun η => K η i)) (size : ∀ η,layerSize (K η)≤z) :
    let f := fun η => b η*appellStart hν hg he (η/n) hs R w (K η) T
    Integrable f ∧ ‖∫ η,f η‖≤(∫ η,‖b η‖)*(Real.sqrt (T/((n:ℝ)+1))*
      iterationCost c C ε R (markIntegral (R 0) w) (timeSize (R 0) w) z k) := by
  intro f
  have i : Integrable f := appell_start_integrable hν hg he hn hs ht R a.mem h
  obtain ⟨j,q⟩ := terminal_sum_cancellation hν hg he hn hs R a.mem h k
  refine ⟨i,?_⟩
  rw [←add_zero (∫ η,f η),←q,←integral_add i j,←integral_mul_const]
  apply norm_integral_le_of_norm_le (hb.norm.mul_const _)
  filter_upwards with η
  dsimp only [f]
  rw [←mul_add,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (before_frequency_integration hν hg he hn (η/n) hs R w (K η) ht control a d).trans
    (mul_le_mul_of_nonneg_left (iteration_cost_mono R k he (mark_integral_nonneg _ _)
      (Real.sqrt_nonneg _) (size η)) (Real.sqrt_nonneg _))

include hn in
/-- Replace the Fourier cancellation premise by the paper's time
representation and support of the clock kernel. The operator estimate
on the specific quadratic family remains an explicit input. -/
theorem time_input_layer_bound {B G : ℝ} (ht : 0≤B*n) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (d : SourceDegreeBudget ν g ε C k)
    (hb : Integrable b) (kernel : ∀ r,B≤r → (∫ η : ℝ,portPhase η r*b η)=0)
    {s : Set ℝ} (ms : MeasurableSet s) (nonneg : ∀ t ∈ s,0≤t)
    {v : ℝ → ComplexSlots J 2} (hv : ∀ i,IntegrableOn (fun t => v t i) s)
    (gp : 0≤G)
    (op : ∀ η (x : J → ℂ),cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x) :
    let f := fun η => b η*appellStart hν hg he (η/n) hs R w (frequencyInput n M s v η) (B*n)
    Integrable f ∧ ‖∫ η,f η‖≤(∫ η,‖b η‖)*(Real.sqrt (B*n/((n:ℝ)+1))*
      iterationCost c C ε R (markIntegral (R 0) w) (timeSize (R 0) w) (Real.sqrt 2*G) k) :=
  integrated_layer_bound hν hg he hn hs ht control a d hb
    (late_frequency_input hn hb kernel ms nonneg hv)
    (fun η => quadratic_matrix_size _ gp (op η))

end
end SlabHeat3D
