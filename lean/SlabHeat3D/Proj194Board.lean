import SlabHeat3D.Proj194Column
import SlabHeat3D.Proj194Identity
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M L : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (L+1)
local notation "Z" => symmetricDegrees (SlabCoord (Site n M)) L
local notation "F₀" => lowGramColumn (n:=n) (M:=M) (L:=L) (k:=L+1) p zero_le_one a s
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) p zero_le_one a s
local notation "D" => Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((L+1:ℕ):ℝ)+1)^2)
local notation "O" => physicalGrade p zero_le_one a U
local notation "P" => projectedGram p zero_le_one a s
local notation "N" => normalizedGram U γ
local notation "Sm" => ε*Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4)≤1/10

/-- Squared Gibbs norms of the actual lower projection and of its
gradient, with the degree of every differentiated remainder. -/
def projection194 (K : X) (r : ℝ) : Prop :=
  let f := energyAppellTensor U γ K-O K
  Integrable (fun x => ‖f x‖^2) γ ∧
  (∫ x,‖f x‖^2 ∂γ)/V≤8*r^2 ∧
  (∀ i,energyPartial U⁻¹ i f ∈ phasePolys n M (L-1) ∧
    Integrable (fun x => ‖energyPartial U⁻¹ i f x‖^2) γ) ∧
  (∑ i,∫ x,‖energyPartial U⁻¹ i f x‖^2 ∂γ)/V≤8*(L:ℝ)*r^2

theorem project194 (sm : Sm) (T : Z →ₗ[ℂ] Z) (right : ∀ x,G (T x)=x)
    (bound : ∀ z,cMass (T z).val≤4*cMass z.val)
    (K : X) {r : ℝ} (h : cMass (F₀ (factorialInput K)).val≤r^2*V) :
    projection194 p a s K r := by
  let z := T (F₀ (factorialInput K))
  have hZ : (∑ i,‖z.val i‖^2)≤4*(r^2*V) :=
    (bound _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have u := lower_evaluation_square p zero_le_one a s
    (principal_gram_small (le_refl L) le_rfl sm a) z
  have w := lower_gradient_power p zero_le_one a s (le_refl L) le_rfl sm z
  have e : energyAppellTensor U γ K-O K=lowerEvaluation U γ z.val := by
    rw [physical_grade_eq p zero_le_one a (grade_by_inverse p zero_le_one a s T right K),
      sub_sub_cancel]
  unfold projection194
  rw [e]
  refine ⟨u.1,(div_le_iff₀ slab_volume_pos).mpr ?_,fun i =>
    ⟨(w.1 i).1,(w.1 i).2.2⟩,(div_le_iff₀ slab_volume_pos).mpr ?_⟩
  · exact (u.2.trans (mul_le_mul_of_nonneg_left hZ (by norm_num))).trans_eq (by ring)
  · exact (w.2.trans (mul_le_mul_of_nonneg_left hZ (by positivity))).trans_eq (by ring)

/-- Keep the small column on the input side of the Schur correction.
The unrestricted output costs one power by R21 §2. -/
theorem correction194 (T : Z →ₗ[ℂ] Z)
    (bound : ∀ z,cMass (T z).val≤4*cMass z.val)
    (K : X) {r : ℝ} (rp : 0≤r) (h : cMass (F₀ K).val≤r^2*V) :
    layerSize (P T K-act194 N K)≤2*D*ε*r := by
  let R := principalRows J (Nat.le_succ L)
  let z := T (F₀ K)
  let y := topGramRows p zero_le_one a s R z.val
  have e := gram_restrict_bound _ (degree_gram_difference p zero_le_one a s) (topColumns J (L+1)) (principalRows J (Nat.le_succ L)) z.val
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,harmonic_lower_to_top,sub_zero] at e
  have v : cMass y≤(ε*D)^2*(4*(r^2*V)) := e.trans
    (mul_le_mul_of_nonneg_left ((bound _).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))) (sq_nonneg _))
  have eq : P T K-act194 N K= -y := by
    change act194 N K-y-act194 N K= -y
    abel
  have vp : 0<V := slab_volume_pos
  rw [eq,layerSize,div_le_iff₀ (Real.sqrt_pos.mpr vp)]
  apply (sq_le_sq₀ (coeff_nonneg _) (by positivity)).mp
  rw [c_length_sq,mul_pow,Real.sq_sqrt vp.le,show cMass (-y)=cMass y by simp [cMass]]
  exact v.trans_eq (by ring)

end
end SlabHeat3D.EulerSum
