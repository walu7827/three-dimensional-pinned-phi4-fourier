import SlabHeat3D.FlightEnergyDrift
import SlabHeat3D.CausalPorts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
/-- Initial packet v_n of R6. Its centre need not be an integer on the
return leg. The carrier phase is measured from that centre. -/
def flightInput (P : FlightData n) (p : Face M) :=
  polarLift p P.s (fun r : Fin (n+1) => openPacket P.g n P.b r*
    Complex.exp (((r.val:ℂ)-P.b)*P.k*I))

def flightError (P : FlightData n) (p : Face M) (J : ℕ) (t : ℝ) :=
  slabEvolution U t (flightInput P p)-flightEnergy U P p J t

def flightCost (K : Mat) (P : FlightData n) (p : Face M) (J : ℕ) (B : ℝ) :=
  cLength (flightEnergy U P p J 0-flightInput P p)+
    ∫ t in Set.Icc 0 B,cLength (flightDefect P p K J t)

theorem reverse_difference_length {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    cLength (x-y)=cLength (y-x) := by
  simp only [cLength,cMass,Pi.sub_apply]
  congr 1
  exact sum_congr rfl fun i _ => congrArg (fun r : ℝ => r^2) (norm_sub_rev (x i) (y i))

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs
variable (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (slabFlight (n:=n) hν he hs p s k b g)
include hg

/-- R6 after (48), prior to taking the slab limit. The same error
budget controls the entire trajectory and both outgoing faces. -/
theorem physical_flight_bounds (J : ℕ) {B : ℝ} (hB : 0≤B) :
    (∀ t ∈ Set.Icc 0 B,cLength (flightError A P p J t)≤flightCost A K P p J B) ∧
    Real.sqrt (∫ t in Set.Icc 0 B,cLength (fun o => flightError A P p J t (faceIndex o))^2)≤
      Real.sqrt (1/2)*flightCost A K P p J B := by
  have c := flight_source_cont (n:=n) hν he hs p s k b g hg J
  have d := flight_energy_deriv (n:=n) hν he hs p s k b g hg J
  have e := reverse_difference_length (flightInput P p) (flightEnergy A P p J 0)
  constructor
  · intro t ht
    have a := energy_duhamel_bound hν he hs (flightInput P p) c d ht
    simp only [momentum_source_length,e] at a
    exact a
  · have a := ports_duhamel_bound hν he hs (flightInput P p) c d hB
    simp only [momentum_source_length,e] at a
    exact a

end
end SlabHeat3D
