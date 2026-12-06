import SlabHeat3D.PhysicalImpact
import SlabHeat3D.DualBalance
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

open Matrix

private theorem state_mass_loss (v : E → ℝ) (t : ℝ) :
    HasDerivAt (fun r => legMass (oneStateFlow A r v))
      (-2*legMass (readPorts (oneStateFlow A t v))) t := by
  apply (leg_mass_derivative (one_state_flow_derivative A v t)).congr_deriv
  rw [energy_drift_matrix_action,physical_hartree_drift_dissipation hν unitSpring he hs,ports_mass]
  ring

/-- Differentiate the real state pairing in (44), with the original two faces. -/
theorem state_pair_loss (v w : E → ℝ) (t : ℝ) :
    HasDerivAt (fun r => oneStateFlow A r v ⬝ᵥ oneStateFlow A r w)
      (-2*(readPorts (oneStateFlow A t v) ⬝ᵥ readPorts (oneStateFlow A t w))) t := by
  have d := (((state_mass_loss hν he hs (v+w) t).sub
    (state_mass_loss hν he hs v t)).sub (state_mass_loss hν he hs w t)).div_const 2
  have add (a b : E → ℝ) : readPorts (a+b)=readPorts a+readPorts b := rfl
  simp only [map_add,add] at d
  simp_rw [←mass_polarization]
  apply d.congr_deriv
  ring

theorem state_basis_entry (t : ℝ) (i j : E) :
    oneStateFlow U t (Pi.single i 1) j=coefficientEntry U t i j := by
  have e := coefficient_state_flow_duality U (Pi.single j 1) (Pi.single i 1) t
  rw [single_dotProduct,dotProduct_single,one_mul,mul_one] at e
  exact e.symm

theorem entry_pair_loss (i j : E) (t : ℝ) :
    HasDerivAt (fun r => ∑ a,(coefficientEntry A r j a:ℂ)*(coefficientEntry A r i a:ℂ))
      (-2*∑ o : BathPort M,(coefficientEntry A t j (faceIndex o):ℂ)*
        (coefficientEntry A t i (faceIndex o):ℂ)) t := by
  have d := (state_pair_loss hν he hs (Pi.single j 1) (Pi.single i 1) t).ofReal_comp
  simpa only [Function.comp_def,dotProduct,readPorts,state_basis_entry,faceIndex,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat] using d

end
end SlabHeat3D
