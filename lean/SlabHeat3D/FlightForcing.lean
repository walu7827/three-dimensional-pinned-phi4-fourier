import SlabHeat3D.PhysicalLayerLimit
import SlabHeat3D.CoefficientLength
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Left side of the original damped displacement equation. By (46) the
first and second time derivatives are siteFlight of orders one and two. -/
def flightDefect (P : FlightData n) (p : Face M)
    (K : Matrix (Site n M) (Site n M) ℝ) (J : ℕ) (t : ℝ) (i : Site n M) :=
  siteFlight P p J 2 t i+faceFriction i*siteFlight P p J 1 t i+
    (complexStiffness K *ᵥ siteFlight P p J 0 t) i

def wallSource (P : FlightData n) (p : Face M) (J : ℕ) (t : ℝ) :=
  flightLift p (fun l : N => (if l=0 then unpairedGhost P J t false else 0)+
    (if l=Fin.last n then unpairedGhost P J t true else 0))

theorem wall_source_length (P : FlightData n) (p : Face M) (J : ℕ) (t : ℝ) :
    cLength (wallSource P p J t)≤‖unpairedGhost P J t false‖+‖unpairedGhost P J t true‖ := by
  apply (flight_lift_length_le _ _).trans
  apply (sum_le_sum (fun _ _ => norm_add_le _ _)).trans
  simp [sum_add_distrib,apply_ite norm]

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
    (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "U" => (by norm_num : (0:ℝ)≤1)
local notation "K" => (physicalHartree n M hν U he hs)
local notation "P" => (slabFlight (n:=n) hν he hs p s k b g)
local notation "V" => (openLayerContrast hν he hs n M)
include hg

theorem physical_forcing_sum (J : ℕ) (t : ℝ) :
    flightDefect P p K J t=(∑ j ∈ Finset.range (J+1),flightLayerSource P p V j t)+
      wallSource P p J t := by
  funext i
  rw [flightDefect,physical_flight_equation hν he hs p s k b g hg,Pi.add_apply,sum_apply]
  simp only [siteFlight,wallSource,flightLayerSource,flightLift,flightTrain,mul_sum,sum_mul,mul_assoc]

theorem physical_forcing_cont (J : ℕ) : Continuous (fun t => cLength (flightDefect P p K J t)) := by
  have c (l : ℕ) (i : Site n M) : Continuous (fun t => siteFlight P p J l t i) :=
    continuous_iff_continuousAt.mpr fun t => (site_flight_deriv hν he hs p s k b g hg J l t i).continuousAt
  unfold cLength cMass
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  unfold flightDefect Matrix.mulVec dotProduct
  exact (((c 2 i).add (continuous_const.mul (c 1 i))).add
    (continuous_finset_sum _ (fun r _ => continuous_const.mul (c 0 r)))).norm.pow 2

theorem physical_forcing_bound (J : ℕ) (t : ℝ) :
    cLength (flightDefect P p K J t)≤
      (∑ j ∈ Finset.range (J+1),cLength (flightLayerSource P p V j t))+
      (‖unpairedGhost P J t false‖+‖unpairedGhost P J t true‖) := by
  rw [physical_forcing_sum hν he hs p s k b g hg]
  apply (coeff_add _ _).trans
  refine add_le_add ?_ (wall_source_length _ _ _ _)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

end
end SlabHeat3D
