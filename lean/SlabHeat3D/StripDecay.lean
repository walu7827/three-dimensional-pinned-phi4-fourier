import SlabHeat3D.StripLeadingTerm
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def stripCost (s r ℓ A B C : ℝ) :=
  leadingCost s ℓ A C+
    ℓ*(comparisonCost r (8*s) (2/s) A B+8*(8*s)/r*A)

private theorem slower {t : ℝ} (ht : 1≤t) :
    t^(-((3:ℝ)/4))≤t^(-((2:ℝ)/3)) ∧ t⁻¹≤t^(-((2:ℝ)/3)) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le ht (by norm_num),?_⟩
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

theorem stationary_strip_decay {F : Direction → ℝ} {s t r A B C a b : ℝ} {V : Set Direction}
    {o e n : Direction} {j : Bool} {g : ℝ → ℝ} {W : ℝ → ℝ → ℂ}
    (hab : a≤b) (ht : 1≤t) (hr : 0<r) (hs : 0<s) (ha : 0≤A) (hb : 0≤B) (hc : 0≤C)
    (h : OscPatch F s V e n j) (u : StripData F V o e n g a b r A B C W) :
    ‖∫ x in a..b, stripSlice t r F o e n g W x‖≤
      stripCost s r (b-a) A B C*t^(-((2:ℝ)/3)) := by
  have pt : 0<t := by linarith
  have v := fun x hx => graph_curvature hs h u.graph (x := x) hx
  obtain ⟨m,hm,sign⟩ := signed_multiplier hab (by positivity : 0<8*s)
    (fun x hx => (v x hx).2.2.1.continuousAt.continuousWithinAt)
    (fun x hx => (v x hx).2.2.2.1)
  obtain ⟨int,main⟩ := strip_leading hab ht hr hs ha hc h u hm sign
  have err := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => stripSlice t r F o e n g W x-stripWave t m r F o e n g W x)
    (C := comparisonCost r (8*s) (2/s) A B*t^(-((2:ℝ)/3))+8*(8*s)/(t*r)*A)
    (by
      rw [uIoc_of_le hab]
      intro x hx
      have k := Ioc_subset_Icc_self hx
      exact strip_slice_error pt hr hs ha hb h u hm k (sign x k))
  rw [intervalIntegral.integral_sub (strip_integrable hab hr hs h u t) int,
    abs_of_nonneg (sub_nonneg.mpr hab),
    show 8*(8*s)/(t*r)*A=(8*(8*s)/r*A)*t⁻¹ by field_simp] at err
  have l := sub_nonneg.mpr hab
  have p := main.trans (mul_le_mul_of_nonneg_left (slower ht).1 (leading_cost_nonneg hs l ha hc))
  have q := mul_le_mul_of_nonneg_left (slower ht).2
    (by positivity : 0≤(b-a)*(8*(8*s)/r*A))
  have triangle := norm_sub_le_norm_sub_add_norm_sub
    (∫ x in a..b, stripSlice t r F o e n g W x) (∫ x in a..b, stripWave t m r F o e n g W x) 0
  rw [sub_zero,sub_zero] at triangle
  unfold stripCost
  linarith only [triangle,p,q,err]

/-- Direct two dimensional estimate when the normal derivative stays
away from zero. No graph, coordinate change or mixed derivative is used. -/
theorem away_rectangle {F : Direction → ℝ} {s t a b l u δ A : ℝ} {V : Set Direction}
    {e n : Direction} {j : Bool} {P : ℝ → Direction} {W : ℝ → ℝ → ℂ}
    (hab : a≤b) (hlu : l≤u) (ht : 0<t) (hd : 0<δ) (h : OscPatch F s V e n j)
    (inside : ∀ x ∈ Icc a b, ∀ y ∈ Icc l u, P x+y • n ∈ V)
    (away : ∀ x ∈ Icc a b, ∀ y ∈ Icc l u, δ≤|dir F n (P x+y • n)|)
    (sm : ∀ x ∈ Icc a b, ∀ y ∈ Icc l u, ContDiffAt ℝ 1 (W x) y)
    (cost : ∀ x ∈ Icc a b, lineBudget l u (W x)≤A) :
    ‖∫ x in a..b, ∫ y in l..u, carrier t (F (P x+y • n))*W x y‖≤
      4*(t*δ)⁻¹*A*(b-a) := by
  have k (x) (hx : x ∈ Icc a b) :=
    (normal_nonstationary hlu ht h.toPatchType (fun z hz => (h.jets z hz).smooth)
      (inside x hx) hd (away x hx) (sm x hx)).trans
      (mul_le_mul_of_nonneg_left (cost x hx) (by positivity))
  have v := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => ∫ y in l..u, carrier t (F (P x+y • n))*W x y) (C := 4*(t*δ)⁻¹*A)
    (by rw [uIoc_of_le hab]; exact fun x hx => k x (Ioc_subset_Icc_self hx))
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at v

end Dispersion

end
end SlabHeat3D
