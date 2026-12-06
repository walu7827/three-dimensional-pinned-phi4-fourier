import SlabHeat3D.Slice194Derivative
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "D" => (L+1+1:ℕ)
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Sm" => ε*Real.exp (2*gradeExponent ν 1*((((L+1+1):ℕ):ℝ)+1)^4)≤1/10
local notation "Pr" => lowSlice194 p a s
local notation "Er" => lowDerivative194 p a s
open Fin.CommRing
local notation "Main" => fun (K : ComplexSlots (SlabCoord (Site n M)) (L+1+1)) i => energyAppellTensor U γ (headSlices K i)

def lowBounds194 (K : Z) (r : ℝ) : Prop :=
  (∑ i,∫ x,‖Pr K i x‖^2 ∂γ)≤r^2 ∧
  (∑ i,∫ x,‖Er K i x‖^2 ∂γ)≤r^2

/-- The unrestricted testing slot uses the original R21 bounds. -/
def testCost194 (ν : ℝ) (L : ℕ) :=
  Real.sqrt (8*((L+1).factorial:ℝ)*
    Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((L+1:ℕ):ℝ)+1)^2)^2+
    ((L+1:ℕ):ℝ)*Real.exp (gradeExponent ν 1*(((L+1+1:ℕ):ℝ)+1)^2)^2)

theorem general_bounds194 (sm : Sm) {K : Z} (hk : ∀ σ t,K (slotPerm σ t)=K t) :
    lowBounds194 p a s K (testCost194 ν L*ε*cLength K) := by
  obtain ⟨f,hf,b⟩ := slice_projection_power p zero_le_one a s (le_refl D)
    (grade_cost_le_twice ν 1) sm K hk
  have w := (grade_gradient_error p zero_le_one a s (le_refl D)
    (grade_cost_le_twice ν 1) sm K hk (physical_grade_spec p zero_le_one a U K)).2
  have vp : 0<V := slab_volume_pos
  have eq (i) : Pr K i=Main K i-f i := by
    unfold lowSlice194 headSlices
    rw [physical_grade_eq p zero_le_one a (hf i).1]
  unfold testPower at b
  rw [←sum_div,←mul_div_assoc,div_le_div_iff_of_pos_right vp] at b
  dsimp only at w
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right vp] at w
  unfold lowBounds194 testCost194
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),c_length_sq,add_mul,add_mul]
  have kp := c_mass_nonneg K
  constructor
  · simp_rw [eq]
    exact b.trans (le_trans (le_of_eq (by unfold cMass; ring)) (le_add_of_nonneg_right (by positivity)))
  · simp_rw [derivative194 p a s hk]
    exact w.trans (le_trans (le_of_eq (by unfold cMass; ring)) (le_add_of_nonneg_left (by positivity)))

end
end SlabHeat3D.EulerSum
