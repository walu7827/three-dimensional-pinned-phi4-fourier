import SlabHeat3D.QuarticAreaIdentity
import SlabHeat3D.HarmonicQuadraticInput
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory

/-- Express a native test row on the energy coordinates of the initial law. -/
def energyTestRow (W : Root) (v : J → ℝ) (b : J) :=
  ∑ a,v a*chartEntry W⁻¹ a b

theorem energy_test_value (v : J → ℝ) (x : Ph) :
    energyTestRow U v ⬝ᵥ energyChart U x=v ⬝ᵥ energyChart 1 x := by
  have e (a : J) : (∑ b,chartEntry U⁻¹ a b*energyChart U x b)=energyChart 1 x a := by
    cases a with
    | inl i =>
      rw [chart_entry_left]
      simp [energyChart,mulVec_mulVec,(physical_energy_root_inverse hν oneSpring he hs).1]
    | inr i => rw [chart_entry_right]; rfl
  simp only [dotProduct,energyTestRow,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,e]

def recordCov (W : Root) (t : ℝ) (v w : J → ℝ) :=
  oneCoefficientFlow W t (energyTestRow W v) ⬝ᵥ energyTestRow W w

theorem record_cov_native (t : ℝ) (v w : J → ℝ) :
    (recordCov U t v w:ℂ)=
      ∑ a,∑ b,(v a:ℂ)*nativeTwoTime U K⁻¹ t a b*(w b:ℂ) := by
  have sym (i j : J) : chartEntry U⁻¹ j i=chartEntry U⁻¹ i j := by
    cases i <;> cases j
    · rename_i i j
      exact congrArg (fun A : Root => A i j) (physical_energy_root_inverse hν oneSpring he hs).2.2
    · rfl
    · rfl
    · simp [chartEntry,eq_comm]
  rw [native_two_time_chart hν he hs]
  simp only [recordCov,dotProduct,←coefficient_entry_apply,energyTestRow,Complex.ofReal_sum,
    Complex.ofReal_mul,Matrix.mul_apply,evolutionMatrix,complexChart,sum_mul,mul_sum]
  -- Left order is output coefficient, w, input coefficient, v.
  -- Right order is v, w, input coefficient, output coefficient.
  conv_rhs =>
    arg 2; ext a
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  rw [sym j b]
  ring

end
end SlabHeat3D
