import SlabHeat3D.FourthNormal
import SlabHeat3D.FourthClock
import SlabHeat3D.ReturnSeparation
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
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

/-- The four-leg part of R13 (115), including the full oscillatory time interval.
Testing the two polynomial averages avoids any pointwise choice of a projection. -/
theorem fourth_integrated_projection (A : Quad) (T ξ : ℝ) :
    IsHarmonicTwo W (returnClock W C T ξ (fourthInput W A))
      (fourthWick W (integratedHessian (Ioc 0 T) (fourthOutput W A) ξ)) := by
  have a := fourth_input_average hν he hs A T ξ
  have b := fourth_output_average hν he hs A T ξ
  apply (fourth_normal hν he hs a.1 _).mpr
  intro L
  have r := fourth_test_reads hν he hs L
  rw [←(a.2 _ r).2,←(b.2 _ r).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have p := (harmonic_transition_lower hν unitSpring he hs ht.1.le
    (fourth_input_poly hν he hs A)).2
  exact congrArg (portPhase ξ t * ·) ((fourth_normal hν he hs (hartree_perturbation_degree C p) _).mp
    (fourth_output_projection hν he hs A ht.1.le) L)

def fullReturnHessian (U : Root) (A : Quad) (T ξ : ℝ) : Quad :=
  integratedHessian (Ioc 0 T) (fourthOutput U A) ξ +
    returnSiteMatrix U (returnDiagonal U (forceDiagonal U (fourthWick U A)) T ξ)

/-- Exact finite-board quadratic projection of D_F for the two symmetric inputs. -/
theorem fourth_full_projection {A : Quad} (sym : ∀ a b,A a b=A b a) (T ξ : ℝ) :
    IsHarmonicTwo W (duhamelForce W C T ξ (fourthWick W A))
      (fourthWick W (fullReturnHessian W A T ξ)) := by
  have b : IsHarmonicTwo W
      (duhamelForce W C T ξ (fourthWick W A)-returnClock W C T ξ (fourthInput W A))
      (fourthWick W (returnSiteMatrix W
        (returnDiagonal W (forceDiagonal W (fourthWick W A)) T ξ))) :=
    (return_separation hν he hs sym T ξ).2.2.2
  have z := fourth_projection_add (fourth_integrated_projection hν he hs A T ξ) b
  rwa [add_comm,sub_add_cancel] at z

end
end SlabHeat3D
