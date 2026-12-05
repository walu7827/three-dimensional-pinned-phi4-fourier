import SlabHeat3D.QuadraticTransport
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ

def integratedHessian (s : Set ℝ) (H : ℝ → Quad) (ξ : ℝ) (a b : J) :=
  ∫ t in s,portPhase ξ t*H t a b

theorem frequency_half_slots (s : Set ℝ) (H : ℝ → Quad) (η : ℝ) :
    frequencyInput n M s (fun t => halfSlots (H t)) η=halfSlots (integratedHessian s H (η/n)) := by
  funext v
  simp only [frequencyInput,halfSlots,integratedHessian,mul_left_comm _ (1/2:ℂ),integral_const_mul]

omit [NeZero M] in
theorem integrated_symmetric {H : ℝ → Quad} (h : ∀ t a b,H t a b=H t b a)
    (s : Set ℝ) (ξ : ℝ) (a b : J) :
    integratedHessian s H ξ a b=integratedHessian s H ξ b a := by
  unfold integratedHessian
  exact integral_congr_ae (ae_of_all _ fun t => congrArg (portPhase ξ t * ·) (h t a b))

omit [NeZero M] in
theorem half_input_integrable {H : ℝ → Quad} {s : Set ℝ}
    (h : ∀ a b,IntegrableOn (fun t => H t a b) s) (v : Fin 2 → J) :
    IntegrableOn (fun t => halfSlots (H t) v) s :=
  (h (v 0) (v 1)).const_mul (1/2:ℂ)

theorem half_input_operator (s : Set ℝ) (H : ℝ → Quad) {G : ℝ} (gp : 0≤G)
    (bound : ∀ ξ,PairBound (integratedHessian s H ξ) G) (η : ℝ) (x : J → ℂ) :
    cMass (fun b => ∑ a,x a*frequencyInput n M s (fun t => halfSlots (H t)) η ![a,b])≤
      (G/2)^2*cMass x := by
  rw [frequency_half_slots]
  have h := input_pair_scale (bound (η/n)) (1/2)
  rw [show ‖(1/2:ℂ)‖*G=G/2 by norm_num; ring] at h
  exact input_row_mass (by positivity : 0≤G/2) h x

end
end SlabHeat3D
