import SlabHeat3D.ShortDiagramRead
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "G" => gibbs n M ν 1 ε

/-- The two endpoints, frequency term and original force term of
R14 (121), before specializing T to a multiple of the thickness. -/
def shortRate (n : ℕ) (ε T ξ : ℝ) :=
  2*Real.sqrt (1/((n:ℝ)+1))+(|ξ|+ε)*Real.sqrt (T/((n:ℝ)+1))

theorem shortRate_nonneg (n : ℕ) {ε : ℝ} (he : 0≤ε) (T ξ : ℝ) :
    0≤shortRate n ε T ξ := by unfold shortRate; positivity

variable (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
include hν he hn ht

theorem source_slope_bound (c : Field n M) (f : Ph → ℂ) {C : ℝ}
    (m : MemLp f 2 G) (b : MemLp (hartreePerturbation c f) 2 G)
    (h : Real.sqrt (testPower ν 1 ε f)+
      Real.sqrt (testPower ν 1 ε (hartreePerturbation c f))≤C) :
    ‖sourceSlope c ν ε T ξ f‖≤shortRate n ε T ξ*C := by
  have u := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  have v := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h
  have e (t) := (polar_endpoint_power hν he hn t m).trans
    (mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg _))
  have a := (source_read_bound hν zero_le_one he hn ξ ht m).trans
    (mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg _))
  have d := (source_read_bound hν zero_le_one he hn ξ ht b).trans
    (mul_le_mul_of_nonneg_left v (Real.sqrt_nonneg _))
  unfold sourceSlope
  rw [sub_div,mul_div_assoc]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  rw [norm_mul,port_phase_unit,one_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg he]
  exact (add_le_add (add_le_add (add_le_add (e T) (e 0))
    (mul_le_mul_of_nonneg_left a (abs_nonneg ξ))) (mul_le_mul_of_nonneg_left d he)).trans_eq
    (by unfold shortRate; ring)

end
end SlabHeat3D.EulerSum
