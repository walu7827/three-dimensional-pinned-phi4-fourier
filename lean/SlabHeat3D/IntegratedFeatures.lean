import SlabHeat3D.WeightedLagForm
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
variable {α : Type*} [Fintype α] {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {b : α → ℝ → ℝ} {L : α → α → ℝ × ℝ → ℝ}

variable {β : Type*} [Fintype β]

def weightedFeature (b : α → ℝ → ℝ) (f : α → β → ℝ → ℝ) (x : β) (s : ℝ) :=
  ∑ i,b i s*f i x s

theorem integrated_features (hb : ∀ i,MemLp (b i) 2 μ) (f : α → β → ℝ → ℝ)
    (hf : ∀ i x,Continuous (f i x)) :
    (∑ x,(∫ s,weightedFeature b f x s ∂μ)^2)=
      ∫ z,weightedLagForm b (fun i j p => ∑ x,f i x p.1*f j x p.2) z ∂(μ).prod μ := by
  have h (x : β) : Integrable (weightedFeature b f x) μ := by
    apply integrable_finset_sum; intro i _
    exact IntegrableOn.mul_continuousOn ((hb i).integrable (by norm_num))
      (hf i x).continuousOn isCompact_Icc
  have e (z : ℝ × ℝ) :
      weightedLagForm b (fun i j p => ∑ x,f i x p.1*f j x p.2) z =
        ∑ x,weightedFeature b f x z.1*weightedFeature b f x z.2 := by
    unfold weightedLagForm weightedFeature
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm (s:=(univ : Finset β))]
    apply sum_congr rfl; intro i _
    rw [sum_comm (s:=(univ : Finset β))]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun x _ => (h x).mul_prod (h x))]
  exact sum_congr rfl fun x _ => by rw [integral_prod_mul,sq]

theorem triple_dot_feature (a b : β → ℝ) :
    (a ⬝ᵥ b)^3=∑ z : β × β × β,
      (a z.1*a z.2.1*a z.2.2)*(b z.1*b z.2.1*b z.2.2) := by
  simp only [dotProduct,Fintype.sum_prod_type,pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
end
end SlabHeat3D
