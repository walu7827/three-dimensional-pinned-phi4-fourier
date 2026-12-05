import SlabHeat3D.DriftMatrixBound
import SlabHeat3D.ComplexTrace
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


open scoped ComplexConjugate
variable {Y Ω : Type*} [Fintype Y] [MeasurableSpace Ω] {m : Measure Ω}

theorem integrate_array_pair (A : Y → Y → ℝ) (u v : Y → Ω → ℂ)
    (hi : ∀ i r,Integrable (fun x => conj (u i x)*v r x) m) :
    Integrable (fun x => ∑ r,∑ i,(A r i:ℂ)*(conj (u i x)*v r x)) m ∧
    (∫ x,∑ r,∑ i,(A r i:ℂ)*(conj (u i x)*v r x) ∂m)=
      ∑ r,∑ i,(A r i:ℂ)*(∫ x,conj (u i x)*v r x ∂m) := by
  have h (r i) := (hi i r).const_mul (A r i:ℂ)
  have t (r) := integrable_finset_sum univ (fun i _ => h r i)
  refine ⟨integrable_finset_sum univ (fun r _ => t r),?_⟩
  rw [integral_finset_sum _ (fun r _ => t r)]
  apply sum_congr rfl; intro r _
  rw [integral_finset_sum _ (fun i _ => h r i)]
  simp only [integral_const_mul]

private theorem length_integral (u : Y → Ω → ℂ)
    (hu : ∀ i,Integrable (fun x => ‖u i x‖^2) m) :
    MemLp (fun x => cLength (fun i => u i x)) 2 m ∧
    (∫ x,cLength (fun i => u i x)^2 ∂m)=∑ i,∫ x,‖u i x‖^2 ∂m := by
  have h := integrable_finset_sum univ (fun i _ => hu i)
  have a : AEStronglyMeasurable (fun x => cLength (fun i => u i x)) m :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq a]
  simp only [c_length_sq,cMass]
  exact ⟨h,integral_finset_sum _ (fun i _ => hu i)⟩

/-- Contract the matrix before taking the absolute value. Both
vector norms use the sum over all coordinates inside the integral. -/
theorem integrated_array_bound {A : Y → Y → ℝ} {c : ℝ}
    (hc : 0≤c) (ha : ArrayOperatorBound A c) (u v : Y → Ω → ℂ)
    (hu : ∀ i,Integrable (fun x => ‖u i x‖^2) m)
    (hv : ∀ i,Integrable (fun x => ‖v i x‖^2) m)
    (hi : ∀ i r,Integrable (fun x => conj (u i x)*v r x) m) :
    ‖∑ r,∑ i,(A r i:ℂ)*(∫ x,conj (u i x)*v r x ∂m)‖≤
      c*(Real.sqrt (∑ i,∫ x,‖u i x‖^2 ∂m)*Real.sqrt (∑ i,∫ x,‖v i x‖^2 ∂m)) := by
  let f := fun x => cLength (fun i => u i x)
  let g := fun x => cLength (fun i => v i x)
  obtain ⟨p,e⟩ := length_integral u hu
  obtain ⟨q,t⟩ := length_integral v hv
  obtain ⟨z,w⟩ := integrate_array_pair A u v hi
  rw [←w,←e,←t]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono z.norm
    ((p.integrable_mul q).const_mul c) (fun x => array_sesquilinear_bound hc ha _ _)).trans ?_)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=m) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (by simpa using p) (by simpa using q)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using h

end
end SlabHeat3D
