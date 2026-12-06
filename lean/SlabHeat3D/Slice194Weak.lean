import SlabHeat3D.Slice194Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
local notation "O" => physicalGrade p zero_le_one a U
local notation "Ph" => Phase n M
local notation "F" => driftCost ν 1
local notation "A" => energyAppellTensor U γ
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "Pair" => slicePair U γ
local notation "S" => symmetricTensors (SlabCoord (Site n M)) (l+1)
local notation "T₀" => tailForm (energyDriftMatrix U)
local notation "J₀" => ((l+1:ℕ):ℂ)
local notation "j₀" => ((l+1:ℕ):ℝ)

theorem tail_bound194 (H K : X) :
    ‖J₀^2*T₀ (headSlices H) (fun i => multi194 p a s l true (headSlices K i))‖/V≤
      j₀^2*F*stack194 (fun i => layerSize (multi194 p a s l true (headSlices K i)))*
        layerSize H := by
  let f := fun i => multi194 p a s l true (headSlices K i)
  have vp : 0<V := slab_volume_pos
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have e := tail_form_bound fp (energy_drift_bound p zero_le_one a s) (headSlices H) f
  have eq : Real.sqrt (∑ i,cMass (f i))/Real.sqrt V=stack194 (fun i => layerSize (f i)) := by
    rw [←Real.sqrt_div (sum_nonneg fun i _ => c_mass_nonneg _),←stack_layer194,
      Real.sqrt_sq (stack_pos194 _)]
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (sq_nonneg _)) vp.le).trans_eq ?_
  rw [show (∑ i,∑ t,‖headSlices H i t‖^2)=cMass H from
    (slot_sum_head (fun t => ‖H t‖^2)).symm]
  change j₀^2*(F*(cLength H*Real.sqrt (∑ i,cMass (f i))))/V=
    j₀^2*F*stack194 (fun i => layerSize (f i))*(cLength H/Real.sqrt V)
  rw [←eq,←mul_div_assoc (j₀^2*F),div_mul_div_comm,←sq,Real.sq_sqrt vp.le]
  ring

theorem weak194 {r : ℝ} {o : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {q : S →ₗ[ℂ] S}
    (diag : DiagonalGradeEstimate U ν 1 ε r o E q) (H K : S) :
    ‖∑ i,conj (H.val i)*((E (q K)).val-front194 p a s K.val) i‖/V≤
      ‖(∫ x,conj (O H.val x)*equilibriumAction ν 1 ε (O K.val) x ∂γ)-
        J₀^2*Pair (fun i => A (headSlices H.val i)) (fun i => A (headSlices K.val i))‖/V+
      j₀^2*F*stack194 (fun i => layerSize (multi194 p a s l true (headSlices K.val i)))*
        layerSize H.val := by
  have h := (((diag.projection K (q K)).mpr rfl H).2.2).trans (diag.gram H (q K)).2
  rw [physical_grade_eq p zero_le_one a (diag.grade H),
    physical_grade_eq p zero_le_one a (diag.grade K),h]
  refine le_trans ?_ (add_le_add le_rfl (tail_bound194 p a s H.val K.val))
  rw [←slice_identity194 p a s H.property K.property,←add_div]
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  refine le_trans ?_ (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [←mul_sub,norm_mul,Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos (l+1))

end
end SlabHeat3D.EulerSum
