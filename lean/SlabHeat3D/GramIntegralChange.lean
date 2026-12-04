import SlabHeat3D.ArraySandwich
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X Y Ω : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Ω]

theorem gram_integral_change (ρ : Measure Ω) (f : X → Ω → ℝ) (g : Y → Ω → ℝ)
    (h : ∀ i j,Integrable (fun x => f i x*g j x) ρ) (a : X → ℝ) (b : Y → ℝ) :
    Integrable (fun x => (∑ i,a i*f i x)*(∑ j,b j*g j x)) ρ ∧
    (∫ x,(∑ i,a i*f i x)*(∑ j,b j*g j x) ∂ρ)=
      ∑ i,∑ j,a i*b j*(∫ x,f i x*g j x ∂ρ) := by
  have e (x : Ω) : (∑ i,a i*f i x)*(∑ j,b j*g j x)=∑ i,∑ j,a i*b j*(f i x*g j x) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have t (i : X) := integrable_finset_sum Finset.univ (fun j _ => (h i j).const_mul (a i*b j))
  simp_rw [e]
  refine ⟨integrable_finset_sum _ (fun i _ => t i),?_⟩
  rw [integral_finset_sum _ (fun i _ => t i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (h i j).const_mul (a i*b j))]
  simp only [integral_const_mul]

end
end SlabHeat3D
