import SlabHeat3D.TransportHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

local notation "Quad" => J → J → ℂ
variable {ν c ε : ℝ} (hν : 0<ν) (hc : 0≤c) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hc he hs

/-- Integrate on the original interval (0,Bn] with the factor 1/n in
(111). The estimate is independent of the Fourier frequency. -/
theorem bulk_hs_length (A : Quad) (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ) :
    cLength (hsEntries (bulkHessian U A B ξ))≤B*cLength (hsEntries A) := by
  let f := fun t (p : J × J) => portPhase ξ t*bulkTimeHessian U A t p.1 p.2
  have i (p : J × J) : IntegrableOn (fun t => f t p) (Ioc 0 (B*n)) :=
    ((phase_cont ξ).mul (bulk_time_cont U A p.1 p.2)).integrableOn_Ioc
  let d := (n:ℝ)⁻¹*cLength (hsEntries A)
  have h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (B*n)),cLength (f t)≤d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold f bulkTimeHessian
    rw [length_mul,length_mul,port_phase_unit,one_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (transport_hs_contract hν hc he hs A ht.1.le)) (by positivity)
  refine (length_integral_le (f:=f) i (integrable_const d) h).trans_eq ?_
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  unfold d
  field_simp

theorem bulk_hs_difference (A D : Quad) (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ) :
    normalizedHSSq (fun i j => bulkHessian U A B ξ i j-bulkHessian U D B ξ i j)≤
      B^2*normalizedHSSq (fun i j => A i j-D i j) := by
  have t := pow_le_pow_left₀ (coeff_nonneg _)
    (bulk_hs_length hν hc he hs (fun i j => A i j-D i j) hn hb ξ) 2
  rw [mul_pow,c_length_sq,c_length_sq,bulk_difference,hs_entries_mass,hs_entries_mass] at t
  rw [normalizedHSSq,normalizedHSSq,←mul_div_assoc]
  exact div_le_div_of_nonneg_right t slab_volume_pos.le

end
end SlabHeat3D
