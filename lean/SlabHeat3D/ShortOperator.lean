import SlabHeat3D.ShortEnergyBounds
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
theorem short_complex_mul (A D : RM) :
    complexStiffness (A*D)=complexStiffness A*complexStiffness D :=
  Matrix.map_mul (f:=Complex.ofRealHom)

private theorem real_pair (A : RM) {c : ℝ} (p : 0≤c)
    (h : ∀ x,legMass (A *ᵥ x)≤c^2*legMass x) : PairBound (complexStiffness A) c := by
  apply matrix_pair_of_action
  intro z
  exact coeff_of_square p (array_bound_complex (A:=A) (D:=c) h z)

theorem short_initial_bound (H : Root) {a b : ℝ} (p : 0≤a) (h : ShortBounds H a b) :
    PairBound (complexStiffness (shortChart H⁻¹)) a := by
  apply real_pair _ p
  intro x
  let y := shortChart H⁻¹ *ᵥ x
  have e : shortChart H *ᵥ y=x := by
    rw [show y=shortChart H⁻¹ *ᵥ x from rfl,mulVec_mulVec,
      (short_chart_inverse H h.positive).1,one_mulVec]
  have d := h.lower y
  rw [short_energy_dot,e,←leg_length_sq] at d
  have k := d.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_leg_dot_le y x)) p)
  have v : legLength y≤a*legLength x := by
    rcases (Real.sqrt_nonneg (legMass y)).eq_or_lt with z|z
    · exact (show legLength y=0 from z.symm).trans_le (mul_nonneg p (Real.sqrt_nonneg _))
    · apply le_of_mul_le_mul_left _ (show 0<legLength y from z)
      exact (le_of_eq (sq (legLength y)).symm).trans (k.trans_eq (by ring))
  have w := pow_le_pow_left₀ (show 0≤legLength y from Real.sqrt_nonneg _) v 2
  rw [mul_pow,leg_length_sq,leg_length_sq] at w
  exact w

theorem short_flow_bound (H : Root) {a b : ℝ} (p : 1≤a) (r : 0≤b)
    (h : ShortBounds H a b) (g : I → ℝ) (hg : ∀ i,0≤g i) {u : ℝ} (hu : 0≤u) :
    PairBound (complexStiffness (shortProp (shortDrift H g) u)) (a*b) := by
  have ap := zero_le_one.trans p
  apply real_pair _ (mul_nonneg ap r)
  intro x
  refine (h.lower _).trans ((mul_le_mul_of_nonneg_left
    ((short_energy_decreases H h.positive g hg x hu).trans (h.upper x)) ap).trans ?_)
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith only [p] : a≤a^2) (sq_nonneg _)) (leg_mass_nonneg _)

theorem short_cov_bound (H : Root) {a b : ℝ} (p : 1≤a) (r : 0≤b)
    (h : ShortBounds H a b) (g : I → ℝ) (hg : ∀ i,0≤g i) {u : ℝ} (hu : 0≤u) :
    PairBound (complexStiffness (shortCov H g u)) (a*b*a) := by
  have ap := zero_le_one.trans p
  rw [shortCov,short_complex_mul]
  exact matrix_pair_mul (mul_nonneg ap r) ap (short_flow_bound H p r h g hg hu)
    (short_initial_bound H ap h)

end
end SlabHeat3D
