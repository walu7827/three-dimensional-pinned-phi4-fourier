import SlabHeat3D.ForceDiagonal
import SlabHeat3D.ReversedKernel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

/-- Move an incoming momentum column to the two outputs using
S* = Θ S Θ, as required after R13 (114). -/
theorem force_port_reversal (v : J → ℝ) (t : ℝ) (o : BathPort M) :
    oneCoefficientFlow W t v (portLeg n o)=
      -readPorts (oneStateFlow W t (reflectedRow v)) o := by
  have h := coefficient_state_flow_duality W (Pi.single (portLeg n o) 1) (reflectedRow v) t
  rw [single_dotProduct,one_mul] at h
  change _= -(oneStateFlow W t (reflectedRow v) (portLeg n o))
  rw [←h,←coefficient_entry_apply,dotProduct,←sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have e := reversed_kernel W (forward_root_symmetric hν unitSpring he hs) t (portLeg n o) a
  rw [show momentumSign (portLeg n o)= -1 from rfl] at e
  change coefficientEntry W t (portLeg n o) a*v a=
    -(coefficientEntry W t a (portLeg n o)*(v a*momentumSign a))
  linear_combination -v a*e

theorem force_port_row_energy (v : J → ℝ) :
    let f := fun t => legMass (readPorts (oneCoefficientFlow W t v))
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0,f t)≤legMass v/2 := by
  have e (t) : legMass (readPorts (oneCoefficientFlow W t v))=
      legMass (readPorts (oneStateFlow W t (reflectedRow v))) := by
    unfold legMass
    exact sum_congr rfl fun o _ => by
      change (oneCoefficientFlow W t v (portLeg n o))^2=_
      rw [force_port_reversal hν he hs,neg_sq]
  have m : legMass (reflectedRow v)=legMass v := by
    simp [legMass,reflectedRow,Fintype.sum_sum_type,momentumSign]
  dsimp only
  simp_rw [e]
  simpa only [add_zero,m] using state_port_energy hν unitSpring he hs (reflectedRow v) (r:=0) le_rfl

theorem force_pp_input (V : Root) (t : ℝ) (i j : I) :
    ppLeg V t i j=oneCoefficientFlow V t (prow i) (.inr j) := by
  have e : kickVector (Pi.single j 1)=prow j := by
    funext a
    cases a <;> simp [kickVector,Pi.single_apply]
  have h := coefficient_state_flow_duality V (prow i) (prow j) t
  rw [dotProduct_single,single_dotProduct,mul_one,one_mul] at h
  rw [pp_state,e,h]

end
end SlabHeat3D
