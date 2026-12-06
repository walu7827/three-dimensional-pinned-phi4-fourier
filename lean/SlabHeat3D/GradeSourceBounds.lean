import SlabHeat3D.LayerSourceIdentity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "O" => physicalGrade hν hg he U
local notation "F" => sourceRead (n:=n) (M:=M) ν g ε T ξ
local notation "S" => symmetricTensors J (k+1)

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)

local notation "H₀" => Real.sqrt (T/((n:ℝ)+1))
variable {c C D : ℝ}

include hn in
theorem physical_read_bound (ht : 0≤T) {b : ℕ} (hb : k+1≤b)
    (hc : fullGradeExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {x : ComplexSlots J (k+1)} (hx : x ∈ symmetricTensors J (k+1)) :
    ‖F (O x)‖≤H₀*(Real.sqrt (2*((k+1).factorial:ℝ))*layerSize x) := by
  have le : diagonalStarExponent ν g≤C :=
    (component_exponent_le hν g).trans
      ((le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num)).trans hc)
  have sm := diagonal_star_small le he small
  obtain ⟨A,E,Q,h⟩ := diagonal_drift_second_line (n:=n) (M:=M) hν hg he hs hb le_rfl sm
  let y : S := ⟨x,hx⟩
  have eq : O x=A y := physical_grade_eq hν hg he (h.grade y)
  rw [eq]
  exact (source_read_bound hν hg he hn ξ ht
    (temperate_complex_mem hν hg he (grade_growth (h.grade y)))).trans
    (mul_le_mul_of_nonneg_left (grade_star_transfer hν hg he hs h sm y).2 (Real.sqrt_nonneg _))

include hn in
/-- The actual Appell to orthogonal change in the first term of (184). -/
theorem appell_read_difference (ht : 0≤T) {b : ℕ} (hb : k+1≤b)
    (hc : 2*gradeExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {x : ComplexSlots J (k+1)} (hx : x ∈ symmetricTensors J (k+1)) :
    ‖F (energyAppellTensor U γ x)-F (O x)‖≤
      H₀*(ε*Real.exp (C*((b:ℝ)+1)^4)*layerSize x) := by
  have h := physical_grade_spec hν hg he U x
  have a := temperate_complex_mem hν hg he (energy_tensor_growth U γ x)
  have d := temperate_complex_mem hν hg he (grade_growth h)
  have p := ((orthogonal_degree_norm hν hg he hs hb hc small x hx).2 _ h).2
  rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)] at p
  rw [←source_read_sub hν hg he hn ξ ht a d]
  exact (source_read_bound hν hg he hn ξ ht (a.sub d)).trans
    (mul_le_mul_of_nonneg_left p (Real.sqrt_nonneg _))

end
end SlabHeat3D
