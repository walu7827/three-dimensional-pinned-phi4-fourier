import SlabHeat3D.PhysicalGradeRead
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "TG" => Function.HasTemperateGrowth

local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "P" => truePair (n:=n) (M:=M) ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

/-- Complex linearity of the true orthogonal observable, including
its lower-degree correction. No degree estimate is needed here. -/
def physicalGradeMap (B : Mat) : ComplexSlots J (k+1) →ₗ[ℂ] (Ph → ℂ) where
  toFun := physicalGrade hν hg he B
  map_add' := by
    intro x y
    have a := physical_grade_spec hν hg he B x
    have d := physical_grade_spec hν hg he B y
    apply physical_grade_eq
    constructor
    · have e : energyTop B (x+y)=energyTop B x+energyTop B y := by
        funext t
        simp only [energyTop,Pi.add_apply,mul_add,sum_add_distrib]
      rw [e,add_sub_add_comm]
      exact Submodule.add_mem _ a.1 d.1
    · intro p hp
      obtain ⟨i,z⟩ := a.2 hp
      obtain ⟨j,t⟩ := d.2 hp
      change Integrable _ _ ∧ _=0
      simp only [Pi.add_apply,mul_add]
      exact ⟨i.add j,by rw [integral_add i j,z,t,add_zero]⟩
  map_smul' := by
    intro c x
    have a := physical_grade_spec hν hg he B x
    change physicalGrade hν hg he B (c • x)=c • physicalGrade hν hg he B x
    apply physical_grade_eq
    constructor
    · have e : energyTop B (c • x)=c • energyTop B x := by
        funext t
        simp only [energyTop,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,mul_sum]
      rw [e,←smul_sub]
      exact Submodule.smul_mem _ _ a.1
    · intro p hp
      obtain ⟨i,z⟩ := a.2 hp
      change Integrable _ _ ∧ _=0
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
      exact ⟨i.const_mul _,by rw [integral_const_mul,z,mul_zero]⟩

include hν hg he hn in
theorem true_pair_integrable {f : Ph → ℂ} (hf : TG f) (t : ℝ) :
    Integrable (fun x => (trueSource ν g ε t x:ℂ)*f (Θ x)) γ :=
  ((true_source_l2 hν hg he hn t).ofReal (K:=ℂ)).integrable_mul
    ((temperate_complex_mem hν hg he hf).comp_measurePreserving (momentumReverse_gibbs ν g ε))

/-- The final transition acts on the actual Gibbs projection.
At fixed T this is one complex linear functional of the coefficient. -/
def gradeEndpointMap (hn : 0<n) (B : Mat) (T : ℝ) :
    ComplexSlots J (k+1) →ₗ[ℂ] ℂ where
  toFun x := P (physicalGradeMap hν hg he B x) T
  map_add' := by
    intro x y
    rw [map_add]
    simp only [truePair,Pi.add_apply,mul_add]
    exact integral_add
      (true_pair_integrable hν hg he hn (grade_growth (physical_grade_spec hν hg he B x)) T)
      (true_pair_integrable hν hg he hn (grade_growth (physical_grade_spec hν hg he B y)) T)
  map_smul' := by
    intro c x
    rw [map_smul]
    simp only [truePair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,
      integral_const_mul]

theorem linear_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℂ) →ₗ[ℂ] ℂ) (x : ι → ℂ) :
    A x=∑ i,A (Pi.single i 1)*x i := by
  have a (i : ι) : Pi.single i (x i)=x i • (Pi.single i 1 : ι → ℂ) := by
    funext j
    by_cases b : j=i <;> simp [Pi.single_apply,b]
  conv_lhs => rw [←Finset.univ_sum_single x]
  simp_rw [map_sum,a,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end
end SlabHeat3D
