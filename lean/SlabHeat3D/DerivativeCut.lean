import SlabHeat3D.FixedBoxType
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

/-- Ordinary derivatives on the ambient line, including at the two endpoints. -/
def lineD : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | k+1, f => deriv (lineD k f)

theorem line_smooth {x : ℝ} {f : ℝ → ℝ} (h : ContDiffAt ℝ ⊤ f x) (k : ℕ) :
    ContDiffAt ℝ ⊤ (lineD k f) x := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.derivWithin le_top

private theorem slope_lower {a b K : ℝ} {g : ℝ → ℝ} (hab : a≤b)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ g x)
    (l : ∀ x ∈ Icc a b, 1≤K*|deriv g x|) :
    b-a≤K*|g b-g a| := by
  rcases hab.eq_or_lt with rfl|p
  · simp
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope g p
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => ((h y (Ioo_subset_Icc_self hy)).differentiableAt (by simp)).differentiableWithinAt)
  have v := l x (Ioo_subset_Icc_self hx)
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr p),←mul_div_assoc,le_div_iff₀ (sub_pos.mpr p),one_mul] at v
  exact v

/-- Minimize the modulus, allowing the minimizer to be an endpoint.
The factor two avoids a separate root-existence assumption. -/
theorem derivative_cut {a b K : ℝ} {g : ℝ → ℝ} (hab : a≤b) (hk : 0≤K)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ g x)
    (l : ∀ x ∈ Icc a b, 1≤K*|deriv g x|) :
    ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, |x-c|≤2*K*|g x| := by
  have cont : ContinuousOn g (Icc a b) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  obtain ⟨c,hc,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) cont.abs
  refine ⟨c,hc,?_⟩
  intro x hx
  have v : |x-c|≤K*|g x-g c| := by
    rcases le_total c x with p|p
    · rw [abs_of_nonneg (sub_nonneg.mpr p)]
      have sub := Icc_subset_Icc hc.1 hx.2
      exact slope_lower p (fun y hy => h y (sub hy)) (fun y hy => l y (sub hy))
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr p),abs_sub_comm (g x)]
      have sub := Icc_subset_Icc hx.1 hc.2
      exact slope_lower p (fun y hy => h y (sub hy)) (fun y hy => l y (sub hy))
  have u : |g c|≤|g x| := minimal hx
  have w := abs_sub_le (g x) 0 (g c)
  rw [sub_zero,zero_sub,abs_neg] at w
  have r : |g x-g c|≤2*|g x| := by linarith only [u,w]
  linarith only [v,mul_le_mul_of_nonneg_left r hk]

theorem lower_off_cut {a b d t : ℝ} {f : ℝ → ℝ} {k : ℕ} (hab : a≤b)
    (hd : 0<d) (ht : 0<t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤t*d^(k+1)*|lineD (k+1) f x|) :
    ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, 2*d≤|x-c| → 1≤t*d^k*|lineD k f x| := by
  obtain ⟨c,hc,w⟩ := derivative_cut hab (by positivity : 0≤t*d^(k+1))
    (fun x hx => line_smooth (h x hx) k) l
  refine ⟨c,hc,fun x hx p => ?_⟩
  have v := p.trans (w x hx)
  rw [pow_succ] at v
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*d)
  linarith only [v]

end Dispersion

end
end SlabHeat3D
