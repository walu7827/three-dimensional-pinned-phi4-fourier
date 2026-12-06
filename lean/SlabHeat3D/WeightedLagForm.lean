import SlabHeat3D.GramIntegralPositive
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
variable {α : Type*} [Fintype α] {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {b : α → ℝ → ℝ} {L : α → α → ℝ × ℝ → ℝ}

def weightedLagForm (b : α → ℝ → ℝ) (L : α → α → ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  ∑ i,∑ j,(b i z.1*b j z.2)*L i j z

theorem lag_product_integrable (hb : ∀ i,MemLp (b i) 2 μ) (hl : ∀ i j,Continuous (L i j)) :
    Integrable (weightedLagForm b L) ((μ).prod μ) := by
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  have h := ((hb i).integrable (by norm_num)).mul_prod ((hb j).integrable (by norm_num))
  rw [Measure.prod_restrict] at h ⊢
  exact IntegrableOn.mul_continuousOn h (hl i j).continuousOn (isCompact_Icc.prod isCompact_Icc)

theorem lag_diagonal_integrable (hb : ∀ i,MemLp (b i) 2 μ) (hl : ∀ i j,Continuous (L i j)) :
    Integrable (fun t => weightedLagForm b L (t,t)) μ := by
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  have h : Continuous (fun t => L i j (t,t)) := (hl i j).comp (continuous_id.prodMk continuous_id)
  exact IntegrableOn.mul_continuousOn ((hb i).integrable_mul (hb j)) h.continuousOn isCompact_Icc

theorem lag_row_integrable (hb : ∀ i,MemLp (b i) 2 μ) (hl : ∀ i j,Continuous (L i j)) (s : ℝ) :
    Integrable (fun t => weightedLagForm b L (s,t)) μ := by
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  have h : Continuous (fun t => L i j (s,t)) := (hl i j).comp (continuous_const.prodMk continuous_id)
  exact IntegrableOn.mul_continuousOn (((hb j).integrable (by norm_num)).const_mul (b i s))
    h.continuousOn isCompact_Icc

theorem lag_weighted_nonneg (hR : 0<R) (hb : ∀ i,MemLp (b i) 2 μ)
    (hl : ∀ i j,Continuous (L i j)) (sym : ∀ i j s t,L i j (s,t)=L j i (t,s))
    (pos : ∀ k (t : Fin k → ℝ), (∀ a,0≤t a) →
      0≤∑ a,∑ c,weightedLagForm b L (t a,t c)) :
    0≤∫ z,weightedLagForm b L z ∂(μ).prod μ := by
  have h := lag_product_integrable hb hl
  rw [integral_prod _ h]
  have mass : 0<(μ).real univ := by
    rw [Measure.real,Measure.restrict_apply_univ,←Measure.real,Real.volume_real_Icc]
    exact lt_max_of_lt_left (by linarith)
  refine gram_integral_nonneg (K:=fun x y => weightedLagForm b L (x,y)) mass
    (ae_restrict_mem measurableSet_Icc) (lag_diagonal_integrable hb hl) h.integral_prod_left
    (fun x _ => lag_row_integrable hb hl x) ?_ (fun k t ht => pos k t fun i => (ht i).1)
  intro s t
  simp only [weightedLagForm]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym i j s t,mul_comm (b i s)]
end
end SlabHeat3D
