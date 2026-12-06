import SlabHeat3D.TensorCentering
import SlabHeat3D.TrueForceMirror
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

section
variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]

/-- Center every pair separately. Individual terms need not have
zero mean when only their sum is odd under the mirror. -/
theorem finite_centered_pair (μ : Measure Ω) (f : ι → Ω → ℂ) (g : κ → Ω → ℂ)
    (a : ∀ i,Integrable (f i) μ) (b : ∀ j,Integrable (g j) μ)
    (h : ∀ i j,Integrable (fun x => conj (f i x)*g j x) μ) :
    Integrable (fun x => conj (∑ i,f i x)*(∑ j,g j x)) μ ∧
    centeredPair μ (fun x => ∑ i,f i x) (fun x => ∑ j,g j x)=
      ∑ i,∑ j,centeredPair μ (f i) (g j) := by
  have e (x) : conj (∑ i,f i x)*(∑ j,g j x)=∑ i,∑ j,conj (f i x)*g j x := by
    rw [map_sum,sum_mul]
    simp only [mul_sum]
  have t (i) := integrable_finset_sum univ (fun j _ => h i j)
  simp_rw [centeredPair,e]
  refine ⟨integrable_finset_sum _ (fun i _ => t i),?_⟩
  rw [integral_finset_sum _ (fun i _ => t i),integral_finset_sum _ (fun i _ => a i),
    integral_finset_sum _ (fun j _ => b j),map_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => h i j),mul_sum,sum_sub_distrib]

end
variable {ν ε : ℝ}

/-- Pass from the centered estimate to the actual per-volume power.
The integrability evidence also gives membership in the original L². -/
theorem reflected_power {f : Ph → ℂ} (a : Integrable f (gibbs n M ν 1 ε))
    (b : Integrable (fun x => conj (f x)*f x) (gibbs n M ν 1 ε))
    (odd : ∀ x,f (slabReflection x)= -f x) :
    MemLp f 2 (gibbs n M ν 1 ε) ∧
    testPower ν 1 ε f=‖centeredPair (gibbs n M ν 1 ε) f f/(slabVolume n M:ℂ)‖ := by
  let μ := gibbs n M ν 1 ε
  have h := (true_slab_reflection (n:=n) (M:=M) ν ε).hasLaw.integral_comp a.aestronglyMeasurable
  change (∫ x,f (slabReflection x) ∂μ)=∫ x,f x ∂μ at h
  simp_rw [odd,integral_neg] at h
  have z : (∫ x,f x ∂μ)=0 := by
    have t : (2:ℂ)*(∫ x,f x ∂μ)=0 := by linear_combination -h
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have sq (x) : conj (f x)*f x=((‖f x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,Complex.conj_mul']
  have integr : Integrable (fun x => ‖f x‖^2) μ := by
    simp_rw [sq] at b
    simpa only [Complex.ofReal_re] using b.re
  refine ⟨(memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr integr,?_⟩
  change (∫ x,‖f x‖^2 ∂μ)/slabVolume n M=‖centeredPair μ f f/(slabVolume n M:ℂ)‖
  rw [centeredPair,z,map_zero,zero_mul,sub_zero]
  simp_rw [sq,integral_complex_ofReal,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (slab_volume_pos (n:=n) (M:=M)).le,
    abs_of_nonneg (show 0≤∫ x,‖f x‖^2 ∂μ from integral_nonneg fun _ => sq_nonneg _)]

end
end SlabHeat3D.EulerSum
