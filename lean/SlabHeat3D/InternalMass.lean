import SlabHeat3D.InternalPrimitive
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

theorem internal_primitive_mass (i : I) :
    Integrable (internalPrimitive U i) positiveTimes ∧
    (∫ t,‖internalPrimitive U i t‖ ∂positiveTimes)≤1/(2*ν^2) := by
  let f := fun t => legMass (readPorts (oneStateFlow U t (qrow i)))
  have p (t) : ‖internalPrimitive U i t‖≤f t := by
    unfold internalPrimitive contactPair
    refine (norm_sum_le _ _).trans (sum_le_sum fun o _ => ?_)
    have h : ‖faceSign o‖=1 := by unfold faceSign; split <;> simp
    rw [norm_mul,norm_mul,h,mul_one,Complex.norm_real,Real.norm_eq_abs,←pow_two,sq_abs]
  have k := state_port_energy hν oneSpring he hs (qrow i) (r:=0) le_rfl
  simp only [add_zero] at k
  have c : Continuous (internalPrimitive U i) := contact_pair_continuous _ _ _
  have m : Integrable (internalPrimitive U i) positiveTimes :=
    k.1.mono' c.aestronglyMeasurable (ae_of_all _ p)
  refine ⟨m,((integral_mono m.norm k.1 p).trans k.2).trans ?_⟩
  have e : legMass (qrow i)=vH i := by
    simpa only [legMass,dotProduct,pow_two] using site_record_variance hν he hs i
  rw [e]
  have h := ((physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).1 i).2
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end
end SlabHeat3D
