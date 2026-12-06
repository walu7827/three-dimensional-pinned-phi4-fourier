import SlabHeat3D.StaticNormalization
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {α Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

/-- Equal-exponent Hölder with a common bound, obtained by integrating
the pointwise arithmetic-geometric mean inequality. -/
theorem common_product_moment (s : Finset α) (hs : s.Nonempty)
    (F : α → Ω → ℝ) (C : ℝ)
    (hi : ∀ i ∈ s,Integrable (fun x => |F i x|^s.card) ρ)
    (hb : ∀ i ∈ s,(∫ x,|F i x|^s.card ∂ρ)≤C)
    (hp : Integrable (fun x => ∏ i ∈ s,F i x) ρ) :
    (∫ x,∏ i ∈ s,F i x ∂ρ)≤C := by
  have hn := Finset.card_pos.mpr hs
  have hn' : 0<(s.card:ℝ) := by exact_mod_cast hn
  have a (x : Ω) : (∏ i ∈ s,F i x)≤(∑ i ∈ s,|F i x|^s.card)/s.card := by
    have b := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => |F i x|^s.card)
      (by simp) (by simpa using hn') (fun _ _ => by positivity)
    simp only [Real.rpow_one,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.prod_pow,Real.pow_rpow_inv_natCast (Finset.prod_nonneg
        (fun i (_ : i ∈ s) => abs_nonneg (F i x))) hn.ne'] at b
    exact (le_abs_self _).trans (by rw [Finset.abs_prod]; exact b)
  refine (integral_mono hp ((integrable_finset_sum _ hi).div_const _) a).trans ?_
  rw [integral_div,integral_finset_sum _ hi,div_le_iff₀ hn']
  simpa [mul_comm] using Finset.sum_le_sum hb

/-- The mixed moment needed at a maximizing site in R7. -/
theorem mixed_power_le_max {f g : Ω → ℝ} (m : ℕ)
    (hf : Integrable (fun x => |f x|^(m+1)) ρ)
    (hg : Integrable (fun x => |g x|^(m+1)) ρ)
    (hm : (∫ x,|g x|^(m+1) ∂ρ)≤∫ x,|f x|^(m+1) ∂ρ)
    (hp : Integrable (fun x => f x^m*g x) ρ) :
    (∫ x,f x^m*g x ∂ρ)≤∫ x,|f x|^(m+1) ∂ρ := by
  let F := fun j : ℕ => if j=m then g else f
  have e (x) : (∏ j ∈ Finset.range (m+1),F j x)=f x^m*g x := by
    rw [Finset.prod_range_succ,Finset.prod_congr (g:=fun _ => f x) rfl
      (fun j hj => by simp [F,(Finset.mem_range.mp hj).ne])]
    simp [F]
  simp_rw [←e] at hp ⊢
  apply common_product_moment _ (by simp) F _ _ _ hp
  · intro j _
    rw [Finset.card_range]
    by_cases h : j=m <;> simp only [F,if_pos,h] <;> assumption
  · intro j _
    rw [Finset.card_range]
    by_cases h : j=m <;> simp [F,h,hm]


end
end SlabHeat3D
