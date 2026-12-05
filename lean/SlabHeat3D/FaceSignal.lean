import SlabHeat3D.ImpactClock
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
/-- One side of the actual output in (44). False is the left face. -/
def faceSignal (x : E → ℂ) (v : Bool) (t : ℝ) (p : Face M) :=
  slabEvolution U t x (faceIndex (v,p))

theorem face_signal_cont (x : E → ℂ) (v : Bool) (p : Face M) :
    Continuous (fun t => faceSignal U x v t p) :=
  slab_evolution_cont U continuous_id' continuous_const _

theorem face_length_cont (x : E → ℂ) (v : Bool) :
    Continuous (fun t => cLength (faceSignal U x v t)) :=
  reading_length_cont (face_signal_cont U x v)

theorem face_part_le (x : BathPort M → ℂ) (v : Bool) :
    cLength (fun p => x (v,p))≤cLength x := by
  apply Real.sqrt_le_sqrt
  rw [cMass,cMass,Fintype.sum_prod_type (fun o : BathPort M => ‖x o‖^2)]
  exact single_le_sum (f:=fun b => ∑ p,‖x (b,p)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ v)

theorem train_face_length (P : FlightData n) (p : Face M) (J : ℕ) (v : Bool) (t : ℝ) :
    cLength (fun a => flightEnergy U P p J t (faceIndex (v,a)))=
      ‖flightTrain P J 1 t (wallRow n v)‖ := by
  cases v <;> simp only [faceIndex,heatSite,flightEnergy,Sum.elim_inr,if_true,
    Bool.false_eq_true,if_false,left,right,siteFlight,flightLift,Fin.val_zero,
    Fin.val_last,Nat.cast_zero,wallRow,transverse_row_length]

theorem face_signal_sq_le (P : FlightData n) (p : Face M) (J : ℕ) (v : Bool) (t : ℝ) :
    cLength (faceSignal U (flightInput P p) v t)^2≤
      2*cLength (fun o => flightError U P p J t (faceIndex o))^2+
      2*‖flightTrain P J 1 t (wallRow n v)‖^2 := by
  let x := fun o => flightError U P p J t (faceIndex o)
  let y := fun a => flightEnergy U P p J t (faceIndex (v,a))
  have e : faceSignal U (flightInput P p) v t=(fun a => x (v,a))+y := by
    funext a
    simp only [x,y,faceSignal,flightError,Pi.add_apply,Pi.sub_apply,sub_add_cancel]
  have h := (coeff_add (fun a => x (v,a)) y).trans (add_le_add (face_part_le x v) le_rfl)
  rw [e,←train_face_length U P p J v t]
  apply (pow_le_pow_left₀ (coeff_nonneg _) h 2).trans
  change (cLength x+cLength y)^2≤2*cLength x^2+2*cLength y^2
  nlinarith [sq_nonneg (cLength x-cLength y)]

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs
variable (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (slabFlight (n:=n) hν he hs p s k b g)
include hg in
theorem port_error_cont (J : ℕ) :
    Continuous (fun t => cLength (fun o => flightError A P p J t (faceIndex o))^2) := by
  apply Continuous.pow
  apply reading_length_cont
  intro o
  exact (slab_evolution_cont A continuous_id' continuous_const (faceIndex o)).sub
    (continuous_iff_continuousAt.mpr fun t =>
      (flight_energy_deriv hν he hs p s k b g hg J t (faceIndex o)).continuousAt)

end
end SlabHeat3D
