import SlabHeat3D.DiagonalDriftSecondLine
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

/-- The two readings at time zero, in the paper's energy chart.
False selects the position row and true selects momentum. -/
def siteReadingRow (A : Matrix I I ℝ) (p : Bool) (i : I) : J → ℝ :=
  chartEntry A (if p then .inr i else .inl i)

theorem site_momentum_read (i : I) (x : Ph) :
    (∑ a,siteReadingRow U⁻¹ true i a*energyChart U x a)=x.2 i :=
  chart_entry_right _ _ _

private theorem root_on_row (i r : I) :
    (U *ᵥ (fun t => U⁻¹ i t)) r=(if i=r then 1 else 0) := by
  have e (t) : U⁻¹ i t=U⁻¹ t i :=
    congrArg (fun A => A t i) (physical_energy_root_inverse hν hg he hs).2.2
  simp_rw [e]
  change (U*U⁻¹) r i=_
  rw [(physical_energy_root_inverse hν hg he hs).2.1,Matrix.one_apply]
  simp only [eq_comm (a:=r) (b:=i)]

/-- C a_i is minus b_i. This is the row read after a coefficient
leg has been acted on by the transpose. -/
theorem drift_position_sign (i : I) :
    B *ᵥ siteReadingRow U⁻¹ false i= -siteReadingRow U⁻¹ true i := by
  rw [energy_drift_matrix_action]
  funext r
  cases r <;> simp [energyLinearDrift,siteReadingRow,chartEntry,root_on_row hν hg he hs]
  simp [Matrix.mulVec,dotProduct]

theorem transpose_position_sign (i : I) :
    Bᵀ *ᵥ siteReadingRow U⁻¹ false i=siteReadingRow U⁻¹ true i := by
  funext r
  cases r with
  | inl r =>
    simp [Matrix.mulVec,dotProduct,energyDriftMatrix,Fintype.sum_sum_type,siteReadingRow,chartEntry]
  | inr r =>
    have e (t) : U t r=U r t := congrArg (fun A => A r t) (forward_root_symmetric hν hg he hs)
    simpa [Matrix.mulVec,dotProduct,energyDriftMatrix,Fintype.sum_sum_type,siteReadingRow,
      chartEntry,e] using root_on_row hν hg he hs i r

theorem position_reads_transposed_leg (i : I) (z : J → ℂ) :
    (∑ a,(siteReadingRow U⁻¹ false i a:ℂ)*(∑ r,(B r a:ℂ)*z r))=
      -(∑ r,(siteReadingRow U⁻¹ true i r:ℂ)*z r) := by
  simp only [mul_sum]
  rw [sum_comm,←sum_neg_distrib]
  apply sum_congr rfl; intro r _
  have e := congrFun (drift_position_sign hν hg he hs i) r
  change (∑ a,B r a*siteReadingRow U⁻¹ false i a)= -siteReadingRow U⁻¹ true i r at e
  rw [←neg_mul,←Complex.ofReal_neg,←e,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl; intro a _
  rw [Complex.ofReal_mul]; ring

end
end SlabHeat3D
