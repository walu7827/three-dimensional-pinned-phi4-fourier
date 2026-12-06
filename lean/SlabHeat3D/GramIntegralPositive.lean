import SlabHeat3D.GramAverage
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter
theorem gram_integral_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s : Set X} {K : X → X → ℝ}
    (hm : 0<μ.real Set.univ) (supp : ∀ᵐ x ∂μ,x ∈ s)
    (hd : Integrable (fun x => K x x) μ)
    (hr : Integrable (fun x => ∫ y,K x y ∂μ) μ)
    (hk : ∀ x ∈ s, Integrable (K x) μ)
    (sym : ∀ x y,K x y=K y x)
    (pos : ∀ k (t : Fin k → X), (∀ i,t i ∈ s) → 0≤∑ i,∑ j,K (t i) (t j)) :
    0≤∫ x,∫ y,K x y ∂μ ∂μ := by
  let m := μ.real Set.univ
  let r := fun x => (∫ y,K x y ∂μ)/m
  let D := (∫ x,K x x ∂μ)/m
  let A := (∫ x,r x ∂μ)/m
  have mp : 0<m := hm
  have div (a : ℝ) : a=m*(a/m) := by field_simp
  have lin (n : ℕ) : 0≤D+(n:ℝ)*A := by
    have h := gram_average_labels (D:=D) (A:=A) mp rfl supp hd (hr.div_const m) hk
      (div _) (div _) (fun _ _ => div _) sym pos (n+1) 0 Fin.elim0 (fun i => Fin.elim0 i)
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero,zero_add,Nat.cast_add,
      Nat.cast_one] at h
    apply nonneg_of_mul_nonneg_right _ (show 0<(n:ℝ)+1 by positivity)
    linarith only [h]
  have ha : 0≤A := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (D / -A)
    have w := (div_lt_iff₀ (neg_pos.mpr h)).mp hn
    linarith only [w,lin n]
  unfold A r at ha
  rw [integral_div] at ha
  rw [le_div_iff₀ mp,zero_mul,le_div_iff₀ mp,zero_mul] at ha
  exact ha
end
end SlabHeat3D
