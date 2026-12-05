import SlabHeat3D.OddPolynomial
import SlabHeat3D.PacketDensityInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

local notation "Quad" => J → J → ℂ
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν c ε : ℝ} (hν : 0<ν) (hc : 0≤c) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hc he hs

def hsEntries (A : Quad) (p : J × J) := A p.1 p.2

theorem hs_entries_mass (A : Quad) :
    cMass (hsEntries A)=∑ i,cMass (A i) := by
  simp [cMass,hsEntries,Fintype.sum_prod_type]

theorem transport_difference (V : Mat) (A D : Quad) (t : ℝ) :
    transportedHessian V (fun i j => A i j-D i j) t=
      fun i j => transportedHessian V A t i j-transportedHessian V D t i j := by
  funext i j
  simp only [transportedHessian,cPair,mul_sub,sub_mul,sum_sub_distrib]

private theorem half_mass (A : Quad) : cMass (halfSlots A)=‖(1/2:ℂ)‖^2*cMass (hsEntries A) := by
  unfold cMass
  rw [←Equiv.sum_comp (finTwoArrowEquiv J).symm,mul_sum]
  apply sum_congr rfl
  intro p _
  change ‖(1/2:ℂ)*A p.1 p.2‖^2=‖(1/2:ℂ)‖^2*‖A p.1 p.2‖^2
  rw [norm_mul,mul_pow]

/-- R13 after (113). Both actions of the actual S(t) are contractive
on HS error, even for a nonsymmetric finite translation approximant. -/
theorem transport_hs_contract (A : Quad) {t : ℝ} (ht : 0≤t) :
    cMass (hsEntries (transportedHessian U A t))≤cMass (hsEntries A) := by
  have p := propagate_contract hν hc he hs ht (halfSlots A)
  rw [transport_half_slots,half_mass,half_mass] at p
  exact le_of_mul_le_mul_left p (by norm_num)

theorem transport_hs_difference (A D : Quad) {t : ℝ} (ht : 0≤t) :
    normalizedHSSq (fun i j => transportedHessian U A t i j-transportedHessian U D t i j)≤
      normalizedHSSq (fun i j => A i j-D i j) := by
  rw [←transport_difference,normalizedHSSq,normalizedHSSq,←hs_entries_mass,←hs_entries_mass]
  exact div_le_div_of_nonneg_right (transport_hs_contract hν hc he hs _ ht) slab_volume_pos.le

theorem bulk_difference (V : Mat) (A D : Quad) (B ξ : ℝ) :
    bulkHessian V (fun i j => A i j-D i j) B ξ=
      fun i j => bulkHessian V A B ξ i j-bulkHessian V D B ξ i j := by
  funext i j
  have q (H : Quad) : IntegrableOn (fun t => portPhase ξ t*bulkTimeHessian V H t i j)
      (Ioc 0 (B*n)) := ((phase_cont ξ).mul (bulk_time_cont V H i j)).integrableOn_Ioc
    (μ:=volume) (a:=0) (b:=B*n)
  unfold bulkHessian integratedHessian
  rw [←integral_sub (q A) (q D)]
  simp only [bulkTimeHessian,transport_difference,mul_sub]

end
end SlabHeat3D
