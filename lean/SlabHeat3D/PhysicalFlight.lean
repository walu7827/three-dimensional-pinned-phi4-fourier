import SlabHeat3D.FlightTrain
import SlabHeat3D.FlightLayers
import SlabHeat3D.FlightReflectivity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "hu" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)

def slabFlight (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ)) : FlightData n :=
  ⟨slabBulkMass hν he hs n M p,s,k,b,g⟩

def siteFlight (P : FlightData n) (p : Face M) (J l : ℕ) (t : ℝ) :=
  flightLift p (fun r : N => flightTrain P J l t r.val)

variable (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (slabFlight (n:=n) hν he hs p s k b g)

theorem slab_flight_pos : 0<FlightData.d P :=
  (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν he le_rfl hs p).1

include hg in
theorem site_flight_deriv (J l : ℕ) (t : ℝ) (i : Site n M) :
    HasDerivAt (fun a => siteFlight P p J l a i) (siteFlight P p J (l+1) t i) t :=
  (flight_train_deriv (slab_flight_pos (n:=n) hν he hs p s k b g) hg J l t (i.1.val:ℝ)).mul_const
    (transverseWave p i.2)

include hg in
/-- R6 immediately after (46), before estimating the error. Exact forcing
on the original Hartree slab, with both baths and the full layer potential. -/
theorem physical_flight_equation (J : ℕ) (t : ℝ) (i : Site n M) :
    siteFlight P p J 2 t i+faceFriction i*siteFlight P p J 1 t i+
      (complexStiffness (physicalHartree n M hν hu he hs) *ᵥ siteFlight P p J 0 t) i=
    openLayerContrast hν he hs n M i.1.val*siteFlight P p J 0 t i+
    ((if i.1=0 then unpairedGhost P J t false else 0)+
      (if i.1=Fin.last n then unpairedGhost P J t true else 0))*transverseWave p i.2 := by
  have d := slab_flight_pos (n:=n) hν he hs p s k b g
  have e := flight_layer_equation ν ε (periodicHartreeValue hν hu he n M hs)
    (fun l => hartreeProfile n M hν hu he hs (l,0)) p
    (flightTrain P J 0 t) (flightTrain P J 1 t) (flightTrain P J 2 t)
    (flight_train_stencil d hg J t) i.1
  rw [flight_train_ghost d hg,flight_train_ghost d hg] at e
  unfold siteFlight
  rw [physical_flight_lift,show faceFriction i=normalFriction i.1 from rfl,
    openLayerContrast,layerContrast,dif_pos (Nat.le_of_lt_succ i.1.isLt)]
  unfold flightLift
  linear_combination transverseWave p i.2 * e

end
end SlabHeat3D
