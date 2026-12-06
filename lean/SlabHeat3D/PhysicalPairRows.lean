import SlabHeat3D.PairOperator
import SlabHeat3D.DiagramWeights
import SlabHeat3D.ForceCovarianceBound
import SlabHeat3D.TwoLegBound
import SlabHeat3D.RecordWickMean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def componentRow (t : Bool) (v : Site n M → ℝ) : J → ℝ :=
  if t then Sum.elim 0 v else Sum.elim v 0

theorem component_energy_length (t : Bool) (v : Site n M → ℝ) :
    legLength (energyTestRow U (componentRow t v))≤(1+1/ν)*legLength v := by
  have a : legLength (componentRow t v)=legLength v := by
    unfold legLength legMass
    rw [Fintype.sum_sum_type]
    cases t <;> simp [componentRow]
  rw [←a,←real_length,←real_length]
  have h := transpose_coeff_bound (by positivity : 0≤1+1/ν)
    (inverse_chart_bound (n:=n) (M:=M) hν zero_le_one he hs)
    (fun i => (componentRow t v i:ℂ))
  simpa only [energyTestRow,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm] using h

theorem component_energy_read (t : Bool) (v : Site n M → ℝ) (x : Phase n M) :
    chartRead U (energyTestRow U (componentRow t v)) x=∑ i,v i*siteField t i x := by
  rw [chart_read_value,energy_test_value hν he hs,dotProduct,Fintype.sum_sum_type]
  cases t <;> simp [componentRow,siteField]

def siteMoment (μ : Measure (Phase n M)) (t u : Bool) (i j : Site n M) :=
  ∫ x,siteField t i x*siteField u j x ∂μ

theorem component_pair_form (μ : Measure (Phase n M)) (law : μ=G ∨ μ=H)
    (t u : Bool) (v w : Site n M → ℝ) :
    (∑ i,v i*(∑ j,siteMoment μ t u i j*w j))=
    ∫ x,chartRead U (energyTestRow U (componentRow t v)) x*
      chartRead U (energyTestRow U (componentRow u w)) x ∂μ := by
  have tg (b : Bool) (i : Site n M) : Function.HasTemperateGrowth (siteField b i) :=
    (energyLeg 1 (if b then Sum.inr i else Sum.inl i)).hasTemperateGrowth
  have it (i j) : Integrable (fun x => siteField t i x*siteField u j x) μ := by
    rcases law with rfl|rfl
    · exact (physical_temperate_integrable hν zero_le_one he ((tg t i).mul (tg u j))).1
    · exact harmonic_integrable hν zero_le_one he hs ((tg t i).mul (tg u j))
  let f := fun i j (x : Phase n M) => v i*((siteField t i x*siteField u j x)*w j)
  have k (i j) : Integrable (f i j) μ := ((it i j).mul_const _).const_mul _
  have e (x : Phase n M) :
      (∑ i,v i*siteField t i x)*(∑ j,w j*siteField u j x)=∑ i,∑ j,f i j x := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f
    ring
  simp_rw [component_energy_read hν he hs,e]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => k i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => k i j),mul_sum]
  simp only [f,integral_const_mul,integral_mul_const,siteMoment]

/-- R10 (84) in any of the four physical component blocks. The
self-consistent estimate is retained at order ε² before contraction. -/
theorem site_gap_op (t u : Bool) :
    ‖energyOp (fun i j => ((siteMoment G t u i j-siteMoment H t u i j:ℝ):ℂ))‖≤
      forceGapCost ν*ε^2*(1+1/ν)^2 := by
  have p := force_gap_cost_nonneg hν
  apply real_form_op _ (by positivity)
  intro v w
  simp only [sub_mul,sum_sub_distrib,mul_sub]
  rw [component_pair_form hν he hs G (.inl rfl),component_pair_form hν he hs H (.inr rfl),
    chart_read_pair hν he hs]
  have a := force_covariance_bound hν he hs
    (energyTestRow U (componentRow t v)) (energyTestRow U (componentRow u w))
  refine (a.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (component_energy_length hν he hs t v) (by positivity))
    (component_energy_length hν he hs u w) (Real.sqrt_nonneg _)
    (by unfold legLength; positivity))).trans_eq ?_
  ring

theorem site_reference_op (t u : Bool) :
    ‖energyOp (fun i j => (siteMoment H t u i j:ℂ))‖≤(1+1/ν)^2 := by
  apply real_form_op _ (sq_nonneg _)
  intro v w
  rw [component_pair_form hν he hs H (.inr rfl),chart_read_pair hν he hs]
  refine ((abs_leg_dot_le _ _).trans (mul_le_mul
    (component_energy_length hν he hs t v) (component_energy_length hν he hs u w)
    (Real.sqrt_nonneg _) (by unfold legLength; positivity))).trans_eq ?_
  ring

end
end SlabHeat3D.EulerSum
