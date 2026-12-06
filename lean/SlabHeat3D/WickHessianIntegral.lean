import SlabHeat3D.QuadraticDensityInput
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
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ

theorem integrated_wick {s : Set ℝ} {H : ℝ → Quad}
    (h : ∀ a b,IntegrableOn (fun t => H t a b) s) (ξ : ℝ) (z : J → ℝ) :
    wickTwo (integratedHessian s H ξ) z=∫ t in s,portPhase ξ t*wickTwo (H t) z := by
  let w := fun a b => (z a:ℂ)*z b-if a=b then 1 else 0
  have i (a b) : IntegrableOn (fun t => portPhase ξ t*H t a b*w a b) s := by
    apply Integrable.mul_const
    refine (h a b).norm.mono' ((phase_cont ξ).aestronglyMeasurable.mul (h a b).aestronglyMeasurable) ?_
    filter_upwards with t
    simp [port_phase_unit]
  unfold wickTwo integratedHessian
  simp only [mul_left_comm (portPhase ξ _) (1/2:ℂ),integral_const_mul]
  congr 1
  simp only [mul_sum,←mul_assoc (portPhase ξ _),
    ←integral_mul_const]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))]
  apply sum_congr rfl; intro a _
  rw [integral_finset_sum _ (fun b _ => i a b)]

theorem face_wick_integral (ξ : ℝ) (z : J → ℝ) :
    wickTwo (faceHessian U ξ) z=
      ∫ t in Ioi 0,portPhase ξ t*wickTwo (transportedHessian U faceInitial t) z := by
  rw [←integrated_face,integrated_wick (face_time_integrable hν hg he hs)]
  simp_rw [transport_face]

theorem bulk_wick_integral (V : Mat) (F : Quad) (B ξ : ℝ) (z : J → ℝ) :
    wickTwo (bulkHessian V F B ξ) z=
      (n:ℂ)⁻¹*∫ t in Ioc 0 (B*n),portPhase ξ t*wickTwo (transportedHessian V F t) z := by
  rw [bulkHessian,integrated_wick (bulk_time_integrable V F B),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [wickTwo,bulkTimeHessian,mul_assoc,←mul_sum]
  ring

end
end SlabHeat3D
