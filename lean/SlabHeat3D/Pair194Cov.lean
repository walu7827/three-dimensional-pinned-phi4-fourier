import SlabHeat3D.Sep194Split
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "γ" => gibbs n M ν 1 ε
local notation "e₀" => fun i : J => (Pi.single i 1 : J → ℝ)

def cov194 (B : Mat) (μ : Measure (Phase n M)) : G :=
  Matrix.of fun i j => ∫ x,energyChart B x i*energyChart B x j ∂μ

/-- The paper's D_* in energy coordinates. The identity below also
handles ε=0, without dividing an error estimate by zero. -/
def star194 (B : Mat) (v t : ℝ) : G :=
  (t^2)⁻¹ • (cov194 B (gibbs n M v 1 t)-1)

theorem entry194 (B : Mat) (i j : J) :
    (cov194 B γ-1) i j=forceGap B ν ε (e₀ j) (e₀ i) := by
  simp only [forceGap,chart_read_value,single_dotProduct,one_mul,Matrix.sub_apply,
    Matrix.one_apply,cov194,Matrix.of_apply,Pi.single_apply]
  simp only [mul_comm (energyChart B _ j),eq_comm (a:=j)]

theorem gap_norm194 : ‖cov194 U γ-1‖≤forceGapCost ν*ε^2 := by
  have cp := mul_nonneg (force_gap_cost_nonneg p) (sq_nonneg ε)
  apply op192 cp
  intro x
  have m := force_gap_vector p a s cp (force_covariance_bound p a s) (t:=0) le_rfl x
  have z (y : J → ℝ) : oneCoefficientFlow U 0 y=y := by simp [oneCoefficientFlow]
  simp_rw [z] at m
  have b := pow_le_pow_left₀ (coeff_nonneg _) m 2
  rw [c_length_sq,mul_pow,Real.sq_sqrt (leg_mass_nonneg _)] at b
  have eq (i : J) :
      (∑ j,(cov194 U γ-1) i j*x j)=forceGap U ν ε x (e₀ i) := by
    have t := force_gap_row_sum p a U 0 (e₀ i) x
    simp_rw [z] at t
    have sym (u v : J → ℝ) : forceGap U ν ε u v=forceGap U ν ε v u := by
      simp only [forceGap,mul_comm (chartRead U u _),dotProduct_comm u v]
    rw [sym x,←t]
    refine sum_congr rfl fun j _ => ?_
    rw [entry194,sym (e₀ j),mul_comm]
  simp_rw [eq]
  simpa [cMass,legMass] using b

theorem scale194 : (ε^2) • star194 U ν ε=cov194 U γ-1 := by
  by_cases h : ε=0
  · have t := gap_norm194 (n:=n) (M:=M) p a s
    have z : ε^2=0 := by rw [h]; norm_num
    rw [z,mul_zero] at t
    rw [norm_le_zero_iff.mp t,z,zero_smul]
  exact smul_inv_smul₀ (pow_ne_zero _ h) _

theorem star_norm194 : ‖star194 U ν ε‖≤forceGapCost ν := by
  rw [star194,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases a.eq_or_lt with h|h
  · rw [show ε^2=0 by rw [←h]; norm_num,_root_.inv_zero,zero_mul]
    exact force_gap_cost_nonneg p
  rw [inv_mul_le_iff₀ (by positivity),mul_comm]
  exact gap_norm194 p a s

end
end SlabHeat3D.EulerSum
