import SlabHeat3D.FourthOutput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

theorem fourth_output_cont (U : Root) (A : Quad) (a b : J) :
    Continuous (fun t => fourthOutput U A t a b) := by
  have c (v : J → ℝ) : Continuous (fun t => oneCoefficientFlow U t v) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative U v t).continuousAt
  simp only [fourthOutput,fourthSiteMatrix,fourthCrossMatrix,fourthPairMatrix,Finset.sum_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,dotProduct]
  fun_prop

theorem fourth_output_average (A : Quad) (T ξ : ℝ) :
    PolynomialAverage 6 (volume.restrict (Ioc 0 T)) (portPhase ξ)
      (fun t => fourthWick W (fourthOutput W A t))
      (fourthWick W (integratedHessian (Ioc 0 T) (fourthOutput W A) ξ)) := by
  have i (a b : J) : IntegrableOn (fun t => fourthOutput W A t a b) (Ioc 0 T) :=
    (fourth_output_cont W A a b).integrableOn_Ioc
  have k : halfSlots (integratedHessian (Ioc 0 T) (fourthOutput W A) ξ)=
      fun v => ∫ t in Ioc 0 T,portPhase ξ t*halfSlots (fourthOutput W A t) v := by
    funext v
    simp only [halfSlots,integratedHessian,mul_left_comm _ (1/2:ℂ),integral_const_mul]
  unfold fourthWick
  rw [k]
  exact wick_time_average hν he hs (show 2≤6 by decide) (half_input_integrable i)
    (ae_of_all _ fun _ => rfl) ξ

theorem fourth_input_average (A : Quad) (T ξ : ℝ) :
    PolynomialAverage 6 (volume.restrict (Ioc 0 T)) (portPhase ξ)
      (fun t => hartreePerturbation C (H t (fourthInput W A)))
      (returnClock W C T ξ (fourthInput W A)) := by
  obtain ⟨p,hp,h⟩ := harmonic_time_average hν he hs T ξ (fourth_input_poly hν he hs A)
  have k : returnClock W C T ξ (fourthInput W A)=hartreePerturbation C p := by
    funext x
    have r : ReadsPolys 6 (fun f : Ph → ℂ => f x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact (h _ (r.force (k:=4) C)).2
  rw [k]
  exact ⟨hartree_perturbation_degree C hp,fun _ r => h _ (r.force (k:=4) C)⟩

end
end SlabHeat3D
