import SlabHeat3D.ContactDrift
import SlabHeat3D.ContactMomentum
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

def internalPrimitive (W : Root) (i : I) :=
  contactPair W (energyTestRow W (siteTestRow i)) (energyTestRow W (siteTestRow i))

def internalSlope (W : Root) (i : I) (t : ℝ) :=
  -2*contactPair W (prow i) (energyTestRow W (siteTestRow i)) t

/-- R1 starts the deterministic drift at the physical covariance column. -/
theorem internal_initial (i : I) :
    D (qrow i)=((fun j => K⁻¹ j i),0) := by
  apply Prod.ext
  · funext j
    have h := site_record_initial hν he hs j (siteTestRow i)
    simp only [dotProduct,Fintype.sum_sum_type,position_row_entries] at h
    simp [chartEntry,siteTestRow,Pi.single_apply,mul_ite] at h
    change (∑ k,U⁻¹ j k*qrow i (.inl k))=K⁻¹ j i
    simpa only [position_row_entries,chartEntry] using h
  · funext j
    change qrow i (.inr j)=0
    simp [position_row_entries,chartEntry]

theorem internal_primitive_pair (i : I) {t : ℝ} (ht : 0≤t) :
    internalPrimitive U i t=∫ x : Ph,((x.1 i^2-vH i:ℝ):ℂ)*recordSource U t x ∂ρ := by
  have h := contact_source_pair hν he hs ht (qrow i) (qrow i)
  simpa only [site_read hν he hs,site_record_variance hν he hs,pow_two] using h.symm

theorem internal_zero (i : I) : internalPrimitive U i 0=0 := by
  simp [internalPrimitive,contactPair,oneStateFlow,readPorts,position_row_entries,chartEntry]

theorem contact_pair_continuous (W : Root) (v w : J → ℝ) :
    Continuous (contactPair W v w) := by
  have c (p : J → ℝ) : Continuous (fun t => oneStateFlow W t p) :=
    continuous_iff_continuousAt.mpr fun t => (one_state_flow_derivative W p t).continuousAt
  unfold contactPair readPorts
  fun_prop

theorem internal_slope_continuous (W : Root) (i : I) : Continuous (internalSlope W i) :=
  continuous_const.mul (contact_pair_continuous _ _ _)

/-- The adjoint drift on the two position slots replaces each by minus
its momentum. This is Lᴴ* qᵢ² = -2 qᵢ pᵢ in the pairing with Pᵃ σ. -/
theorem internal_derivative (i : I) (t : ℝ) :
    HasDerivAt (internalPrimitive U i) (internalSlope U i t) t := by
  have h (o : BathPort M) := (position_port_derivative hν he hs i o t).ofReal_comp
  have p := HasDerivAt.fun_sum (u:=Finset.univ) (fun o _ =>
    ((h o).mul_const (faceSign o)).mul (h o))
  apply p.congr_deriv
  rw [internalSlope,contactPair,mul_sum]
  exact sum_congr rfl fun o _ => by push_cast; ring

theorem internal_adjoint (i : I) {t : ℝ} (ht : 0≤t) :
    internalSlope U i t=
      -2*(∫ x : Ph,((x.1 i*x.2 i:ℝ):ℂ)*recordSource U t x ∂ρ) ∧
    internalSlope U i t= -2*recordD U t i := by
  have e (x : Ph) : chartRead U (prow i) x=x.2 i := by
    rw [chart_read_value,single_dotProduct,one_mul]; rfl
  have h := contact_source_pair hν he hs ht (prow i) (qrow i)
  rw [dotProduct_comm,position_row_momentum hν he hs] at h
  simp_rw [e,site_read hν he hs,sub_zero,show ∀ x : Ph,x.2 i*x.1 i=x.1 i*x.2 i from fun _ => mul_comm _ _] at h
  rw [internalSlope,contact_momentum_parts hν he hs i ht]
  exact ⟨congrArg ((-2:ℂ)*·) h.symm,rfl⟩

end
end SlabHeat3D
