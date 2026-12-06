import SlabHeat3D.Birth215Series
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {J Y Z : Type} [Fintype J] [DecidableEq J] [Fintype Y] [Fintype Z]
local notation "G" => Matrix J J ℝ
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- Single out one coordinate, leaving the whole complementary label untouched. -/
def leg215 (e : Y ≃ J × Z) (A : G) (f : Y → ℂ) (y : Y) :=
  ∑ j,(A (e y).1 j:ℂ)*f (e.symm (j,(e y).2))

theorem leg_bound215 (e : Y ≃ J × Z) (A : G) (f : Y → ℂ) :
    cLength (leg215 e A f)≤‖A‖*cLength f := by
  have eq (g : Y → ℂ) : cMass g=∑ z : Z,∑ i : J,‖g (e.symm (i,z))‖^2 := by
    rw [cMass,←e.symm.sum_comp (fun y => ‖g y‖^2),Fintype.sum_prod_type,sum_comm]
  apply coeff_of_square (norm_nonneg _)
  change cMass _≤_
  rw [eq,eq,mul_sum]
  apply sum_le_sum; intro z _
  simp only [leg215,Equiv.apply_symm_apply]
  exact array_bound_complex (array192 (le_refl ‖A‖)) (fun j => f (e.symm (j,z)))

/-- Allow the scalar factors from later legs to be included in the time weight. -/
def timeBound215 (R : ℝ) (F : Y → ℝ → ℂ) (D : ℝ) : Prop :=
  (∀ y,Integrable (F y) (volume.restrict (Icc (0:ℝ) R))) ∧
  ∀ (g : ℝ → ℝ),Continuous g → ∀ H : ℝ,0≤H → (∀ t ∈ Icc (0:ℝ) R,|g t|≤H) →
    cLength (fun y => ∫ t,(g t:ℂ)*F y t ∂volume.restrict (Icc (0:ℝ) R))≤H*D

theorem timeBound215.plain {F : Y → ℝ → ℂ} {D : ℝ} (h : timeBound215 R F D) :
    cLength (fun y => ∫ t,F y t ∂μ)≤D := by
  simpa using h.2 (fun _ => 1) continuous_const 1 zero_le_one (by simp)

theorem mul_time215 {f : ℝ → ℂ} (h : Integrable f μ) {g : ℝ → ℝ} (c : Continuous g) :
    Integrable (fun t => (g t:ℂ)*f t) μ :=
  IntegrableOn.continuousOn_mul (Complex.continuous_ofReal.comp c).continuousOn h isCompact_Icc

def turn215 (e : Y ≃ J × Z) (A : G) (v : ℝ → ℝ) (F : Y → ℝ → ℂ) (y : Y) (t : ℝ) :=
  leg215 e (NormedSpace.exp (v t • A)) (fun z => F z t) y

omit [Fintype Y] [Fintype Z] in
theorem turn_integrable215 (e : Y ≃ J × Z) (A : G) {v : ℝ → ℝ} (c : Continuous v)
    {F : Y → ℝ → ℂ} (h : ∀ y,Integrable (F y) μ) (y : Y) :
    Integrable (turn215 e A v F y) μ := by
  have d : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' A t).continuousAt
  have g := d.comp c
  apply integrable_finset_sum; intro j _
  exact mul_time215 (h _) (((Matrix.entryLinearMap ℝ ℝ (e y).1 j).toContinuousLinearMap.continuous).comp g)

end
end SlabHeat3D.EulerSum
