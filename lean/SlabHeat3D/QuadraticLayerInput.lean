import SlabHeat3D.LayerConclusion
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- A row bound for the quadratic matrix gives the explicit input
factor in (177) and (183), with the full phase dimension 2V. -/
theorem quadratic_input_size (K : ComplexSlots J 2) {G : ℝ} (hg : 0≤G)
    (rows : ∀ x : J,(∑ y : J,‖K ![x,y]‖^2)≤G^2) :
    layerSize K≤Real.sqrt 2*G := by
  have hv : 0<V := slab_volume_pos
  have card : (Fintype.card J:ℝ)=2*V := by
    simp [SlabCoord,Site,Fintype.card_prod,slabVolume,area,pow_two]
    ring
  have b : cMass K≤2*V*G^2 := by
    rw [cMass,←Equiv.sum_comp (finTwoArrowEquiv J).symm,Fintype.sum_prod_type]
    exact (sum_le_sum (fun x _ => rows x)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul,card])
  have q := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_sq hg] at q
  rw [layerSize,div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  exact q.trans_eq (by ring)

theorem quadratic_matrix_size (K : ComplexSlots J 2) {G : ℝ} (hg : 0≤G)
    (op : ∀ z : J → ℂ,cMass (fun y => ∑ x,z x*K ![x,y])≤G^2*cMass z) :
    layerSize K≤Real.sqrt 2*G := by
  apply quadratic_input_size K hg
  intro x
  have h := op (Pi.single x 1)
  rw [←c_length_sq (Pi.single x 1),single_length,one_pow,mul_one] at h
  simpa [cMass,Pi.single_apply,ite_mul] using h

end
end SlabHeat3D
