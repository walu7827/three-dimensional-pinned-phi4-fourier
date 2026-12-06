import SlabHeat3D.SlabEvolution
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
open Matrix

/-- Momentum injection in the original energy coordinates. -/
def momentumSource (v : Z → ℂ) : E → ℂ := Sum.elim 0 v

theorem momentum_source_length (v : Z → ℂ) : cLength (momentumSource v)=cLength v := by
  simp [cLength,cMass,momentumSource,Fintype.sum_sum_type]

theorem complex_energy_drift (q v : Z → ℂ) :
    complexStiffness (energyDriftMatrix U) *ᵥ Sum.elim q v=
      Sum.elim (complexStiffness U *ᵥ v)
        (fun i => -(complexStiffness U *ᵥ q) i-faceFriction i*v i) := by
  funext i
  cases i <;> simp [energyDriftMatrix,complexStiffness,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,Matrix.fromBlocks,Matrix.diagonal,faceFriction,ite_mul,
    apply_ite Complex.ofReal,sub_eq_add_neg]

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs
variable (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (slabFlight (n:=n) hν he hs p s k b g)
include hg

theorem flight_source_cont (J : ℕ) :
    Continuous (fun t => momentumSource (flightDefect P p K J t)) := by
  have c (l : ℕ) (i : Site n M) : Continuous (fun t => siteFlight P p J l t i) :=
    continuous_iff_continuousAt.mpr fun t => (site_flight_deriv hν he hs p s k b g hg J l t i).continuousAt
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact continuous_const
  | inr i =>
    exact ((c 2 i).add (continuous_const.mul (c 1 i))).add
      (continuous_finset_sum _ (fun r _ => continuous_const.mul (c 0 r)))

/-- The forcing in energy coordinates is exactly the original residual
in the momentum component, including both missing bonds and all layers. -/
theorem flight_energy_deriv (J : ℕ) (t : ℝ) (i : E) :
    HasDerivAt (fun a => flightEnergy A P p J a i)
      ((complexStiffness (energyDriftMatrix A) *ᵥ flightEnergy A P p J t) i+
        momentumSource (flightDefect P p K J t) i) t := by
  have sqr : complexStiffness A*complexStiffness A=complexStiffness K := by
    rw [←physical_energy_root_square hν unitSpring he hs,complexStiffness,complexStiffness,Matrix.map_mul]
  rw [flightEnergy,complex_energy_drift,mulVec_mulVec,sqr]
  cases i with
  | inl i =>
    simp only [flightEnergy,Sum.elim_inl,momentumSource,Pi.zero_apply,add_zero]
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      (site_flight_deriv hν he hs p s k b g hg J 0 t j).const_mul (complexStiffness A i j)
  | inr i =>
    simp only [flightEnergy,Sum.elim_inr,momentumSource,flightDefect]
    apply (site_flight_deriv hν he hs p s k b g hg J 1 t i).congr_deriv
    norm_num
    ring

end
end SlabHeat3D
