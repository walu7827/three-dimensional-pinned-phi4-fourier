import SlabHeat3D.LagPositive
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {s : Set X} {K : X → X → ℝ} {r : X → ℝ} {m D A : ℝ}

/-- Integrate one time label in a finite Gram sum. -/
theorem average_one_label (hm : 0<m) (mass : μ.real Set.univ=m)
    (supp : ∀ᵐ x ∂μ,x ∈ s)
    (hd : Integrable (fun x => K x x) μ) (hr : Integrable r μ)
    (hk : ∀ x ∈ s, Integrable (K x) μ)
    (diag : (∫ x,K x x ∂μ)=m*D) (avg : (∫ x,r x ∂μ)=m*A)
    (row : ∀ x ∈ s,(∫ y,K x y ∂μ)=m*r x)
    {k : ℕ} (t : Fin k → X) (ht : ∀ i,t i ∈ s) (b c : ℝ)
    (pos : ∀ x ∈ s,0≤K x x + 2*(∑ i,K (t i) x) + b*r x + c) :
    0≤D+2*(∑ i,r (t i))+b*A+c := by
  have f := integrable_finset_sum univ (fun i _ => hk _ (ht i))
  have h : 0≤∫ x,K x x + 2*(∑ i,K (t i) x) + b*r x + c ∂μ :=
    integral_nonneg_of_ae (supp.mono pos)
  have u : Integrable (fun x => K x x + 2*(∑ i,K (t i) x)) μ := hd.add (f.const_mul 2)
  have v : Integrable (fun x => K x x + 2*(∑ i,K (t i) x) + b*r x) μ := u.add (hr.const_mul b)
  rw [integral_add v (integrable_const c),
    integral_add u (hr.const_mul b),integral_add hd (f.const_mul 2),
    integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _ => hk _ (ht i)),
    integral_const,smul_eq_mul,mass,diag,avg,sum_congr rfl (fun i _ => row _ (ht i)),←mul_sum] at h
  apply nonneg_of_mul_nonneg_right _ hm
  linarith only [h]

/-- Integrating N further labels leaves N diagonal terms and N(N−1)
off-diagonal terms. No continuity of the coefficient functions is needed. -/
theorem gram_average_labels (hm : 0<m) (mass : μ.real Set.univ=m)
    (supp : ∀ᵐ x ∂μ,x ∈ s)
    (hd : Integrable (fun x => K x x) μ) (hr : Integrable r μ)
    (hk : ∀ x ∈ s, Integrable (K x) μ)
    (diag : (∫ x,K x x ∂μ)=m*D) (avg : (∫ x,r x ∂μ)=m*A)
    (row : ∀ x ∈ s,(∫ y,K x y ∂μ)=m*r x)
    (sym : ∀ x y,K x y=K y x)
    (pos : ∀ k (t : Fin k → X), (∀ i,t i ∈ s) → 0≤∑ i,∑ j,K (t i) (t j))
    (N k : ℕ) (t : Fin k → X) (ht : ∀ i,t i ∈ s) :
    0≤(∑ i,∑ j,K (t i) (t j))+2*N*(∑ i,r (t i))+N*D+N*(N-1:ℝ)*A := by
  induction N generalizing k with
  | zero => simpa using pos k t ht
  | succ n ih =>
    let c := (∑ i,∑ j,K (t i) (t j))+2*n*(∑ i,r (t i))+n*D+n*(n-1:ℝ)*A
    have p : ∀ x ∈ s,0≤K x x + 2*(∑ i,K (t i) x) + 2*n*r x + c := by
      intro x hx
      have h := ih (k+1) (Fin.cons x t) (by intro i; cases i using Fin.cases <;> simp [hx,ht])
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_add_distrib] at h
      rw [sum_congr rfl (fun i _ => sym x (t i))] at h
      unfold c
      linarith only [h]
    have h := average_one_label hm mass supp hd hr hk diag avg row t ht _ _ p
    unfold c at h
    push_cast
    linarith only [h]
end
end SlabHeat3D
