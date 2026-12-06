import SlabHeat3D.Return44Difference
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Sq" => Matrix J J ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "X₀" => nativeTwoTime U (physicalHartree n M hν zero_le_one he hs)⁻¹

/-- The row at time zero is the transpose of the covariance column.
Both mixed and position entries are evaluated in the reference law. -/
theorem cov44_zero : cov44 U=fun i => X₀ 0 (.inl i) := by
  have z : evolutionMatrix U 0=1 := by
    ext a b : 1
    simp [evolutionMatrix,coefficient_entry_zero,Matrix.one_apply,eq_comm,apply_ite]
  have d (b j : J) :
      energyLeg 1 b (decodeEnergy U⁻¹ (Pi.single j 1))=chartEntry U⁻¹ j b := by
    cases b with
    | inl i =>
      rw [show energyLeg 1 (.inl i)=siteLeg i by rfl,site_leg_decode]
      cases j with
      | inr => rfl
      | inl l =>
        exact congrArg (fun D : Root => D l i)
          (physical_energy_root_inverse hν zero_le_one he hs).2.2
    | inr i =>
      change (Pi.single j 1 : J → ℝ) (.inr i)=_
      cases j <;> simp [Pi.single_apply,chartEntry,eq_comm]
  have e (i : S) (b : J) : cov44 U i b=(energyLeg 1 b (harmonicVector U (siteLeg i)):ℂ) := by
    cases b with
    | inl j => exact congrArg Complex.ofReal (covariance_column hν he hs false j i).symm
    | inr j => exact congrArg Complex.ofReal (covariance_column hν he hs true j i).symm
  rw [native_two_time_chart hν he hs,z,one_mul]
  funext i b
  simp only [e,harmonicVector,map_sum,map_smul,smul_eq_mul,site_leg_decode,d,
    Complex.ofReal_sum,Complex.ofReal_mul,Matrix.mul_apply,complexChart]

theorem evolution44_cov (t : ℝ) :
    physicalEvolution U t=X₀ t*complexChart U*complexChart U := by
  rw [physical_evolution_chart,native_two_time_chart hν he hs,
    Matrix.mul_assoc (complexChart U⁻¹) (evolutionMatrix U t*complexChart U⁻¹),
    Matrix.mul_assoc (evolutionMatrix U t),
    short_chart_cancel _ _ (physical_energy_root_inverse hν zero_le_one he hs).1,mul_one,
    Matrix.mul_assoc]

def rows44 (E Y : Sq) (j : Fin 4) (i : S) :=
  if j=3 then Y (.inr i) else E (.inl i)

theorem native44_product (A : Sq) (t : ℝ) :
    native44 U A t=rows44 (physicalEvolution U t) (A*complexChart U*physicalEvolution U t) := by
  funext j i
  rw [native44_rows hν he hs,rows44]
  split
  · rfl
  · change ((1 : Sq)*physicalEvolution U t) (.inl i)=_
    rw [one_mul]

end
end SlabHeat3D.EulerSum
