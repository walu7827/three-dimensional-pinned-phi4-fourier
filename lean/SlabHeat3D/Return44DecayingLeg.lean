import SlabHeat3D.Return44BoundedInterval
import SlabHeat3D.ReturnMatrixDecay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Quad" => J → J → ℂ

open Matrix

theorem cov44_chart (l : S) :
    cov44 U l ᵥ* complexChart U=fun b => (siteReadingRow U⁻¹ false l b:ℂ) := by
  have z : evolutionMatrix U 0=1 := by
    ext a b : 1
    simp [evolutionMatrix,coefficient_entry_zero,Matrix.one_apply,eq_comm,apply_ite]
  rw [cov44_zero hν he hs,native_two_time_chart hν he hs,z,one_mul]
  change ((complexChart U⁻¹*complexChart U⁻¹)*complexChart U) (.inl l)=_
  rw [Matrix.mul_assoc,short_chart_cancel _ _ (physical_energy_root_inverse hν zero_le_one he hs).1,mul_one]
  rfl

/-- Either occurrence of an a row in the two edges of (123) gives
the corresponding position or momentum reading with the same i,l. -/
theorem decaying_leg44 (A : Quad) (t : ℝ) (v : Fin 4) (a : v≠3) (i l : S) :
    returnMomentum (native44 U A t v) i l=(newLegEntry U t true i l:ℂ) ∧
    rowJoin (native44 U A t v) (cov44 U) i l=(newLegEntry U t false i l:ℂ) := by
  let r := fun b => (initialReading U t i b:ℂ)
  have e : native44 U A t v i=r ᵥ* complexChart U := by
    fin_cases v
    · rfl
    · rfl
    · rfl
    · exact (a rfl).elim
  have sym : (complexChart U)ᵀ=complexChart U := by
    exact chart_transpose (physical_energy_root_posDef hν zero_le_one he hs)
  constructor
  · rw [returnMomentum,e,newLegEntry]
    simp [Matrix.vecMul,dotProduct,Fintype.sum_sum_type,complexChart,chartEntry,siteReadingRow,
      r,apply_ite]
  · change native44 U A t v i ⬝ᵥ cov44 U l=_
    rw [e,←dotProduct_mulVec,←sym,Matrix.mulVec_transpose,cov44_chart hν he hs,dotProduct_comm]
    simp only [newLegEntry,r,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

end
end SlabHeat3D.EulerSum
