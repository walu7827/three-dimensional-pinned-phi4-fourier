import SlabHeat3D.CrossingTimeSchur
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
variable {R : ℝ}
local notation "λ₀" => volume.restrict (Icc (0:ℝ) R)

theorem crossing_schur {E : ℝ → ℝ} (he : Integrable E λ₀) (hp : ∀ t,0≤E t)
    {K : ℝ × ℝ → ℝ} (hk : Integrable K ((λ₀).prod λ₀)) {C : ℝ} (hc : 0≤C)
    (bound : ∀ s ∈ Icc (0:ℝ) R,∀ t ∈ Icc (0:ℝ) R,
      2*K (s,t)≤C*crossingWeight (s,t)*(E s+E t)) :
    (∫ z,K z ∂(λ₀).prod λ₀)≤12*C*(∫ s,E s ∂λ₀) := by
  let f := fun z : ℝ × ℝ => E z.1*crossingWeight z
  have hf : Integrable f ((λ₀).prod λ₀) := by
    have h := he.mul_prod (integrable_const (μ:=λ₀) (1:ℝ))
    simp only [mul_one] at h
    rw [Measure.prod_restrict] at h ⊢
    exact IntegrableOn.mul_continuousOn h crossing_weight_cont.continuousOn
      (isCompact_Icc.prod isCompact_Icc)
  have one : (∫ z,f z ∂(λ₀).prod λ₀)≤12*(∫ s,E s ∂λ₀) := by
    rw [integral_prod _ hf,←integral_const_mul]
    apply integral_mono_ae hf.integral_prod_left (he.const_mul 12)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=R))] with s hs
    simp only [f]; rw [integral_const_mul,mul_comm 12]
    exact mul_le_mul_of_nonneg_left (crossing_weight_row hs) (hp s)
  have two : (∫ z,2*K z ∂(λ₀).prod λ₀)≤∫ z,C*(f z+f z.swap) ∂(λ₀).prod λ₀ := by
    apply integral_mono_ae (hk.const_mul 2) ((hf.add hf.swap).const_mul C)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume)
      ((measurableSet_Icc (a:=(0:ℝ)) (b:=R)).prod measurableSet_Icc)] with z hz
    obtain ⟨s,t⟩ := z
    apply (bound s hz.1 t hz.2).trans_eq
    simp only [Pi.add_apply,Function.comp_apply,f,crossingWeight,Prod.swap_prod_mk,abs_sub_comm t s]
    ring
  have hs : Integrable (fun z => f (Prod.swap z)) ((λ₀).prod λ₀) := hf.swap
  rw [integral_const_mul,integral_const_mul,integral_add hf hs,integral_prod_swap] at two
  linarith only [two,mul_le_mul_of_nonneg_left one hc]
end
end SlabHeat3D
