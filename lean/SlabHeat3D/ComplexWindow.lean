import SlabHeat3D.WeightedSource
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem complex_power_split {f : E → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ)=(∫ x, (f x).re^2 ∂μ)+(∫ x, (f x).im^2 ∂μ) := by
  have a : MemLp (fun x => (f x).re) 2 μ := hf.re
  have b : MemLp (fun x => (f x).im) 2 μ := hf.im
  rw [←integral_add a.integrable_sq b.integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun x => by linarith [Complex.sq_norm_sub_sq_re (f x)])

theorem complex_from_parts {f : E → ℂ} (a : MemLp (fun x => (f x).re) 2 μ)
    (b : MemLp (fun x => (f x).im) 2 μ) : MemLp f 2 μ := by
  have u : MemLp (fun x => ((f x).re : ℂ)) 2 μ := a.ofReal
  have v : MemLp (fun x => ((f x).im : ℂ)) 2 μ := b.ofReal
  exact (u.add (v.mul_const Complex.I)).ae_eq (ae_of_all _ fun x => Complex.re_add_im (f x))

theorem complex_pair_parts {f : E → ℂ} {g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (g x:ℂ)*f x ∂μ).re=(∫ x, g x*(f x).re ∂μ) ∧
    (∫ x, (g x:ℂ)*f x ∂μ).im=(∫ x, g x*(f x).im ∂μ) := by
  have a : MemLp (fun x => (g x:ℂ)) 2 μ := hg.ofReal
  have b : Integrable (fun x => (g x:ℂ)*f x) μ := a.integrable_mul hf
  constructor
  · exact (integral_re b).symm.trans (integral_congr_ae (ae_of_all _ fun x =>
      Complex.re_ofReal_mul (g x) (f x)))
  · exact (integral_im b).symm.trans (integral_congr_ae (ae_of_all _ fun x =>
      Complex.im_ofReal_mul (g x) (f x)))

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

/-- Complex time weights, including the oscillatory weights in Round 24. -/
theorem complex_weighted_source {a b : ℝ} (ha : 0≤a) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Ioc a b))) :
    let H := fun x => ∫ t in Ioc a b, (R t x:ℂ)*w t
    MemLp H 2 G ∧ (∫ x, ‖H x‖^2 ∂G) ≤ area M*(∫ t in Ioc a b, ‖w t‖^2) := by
  intro H
  have sub := Ioc_subset_Ioc ha (Real.le_coe_toNNReal b)
  obtain ⟨B,_,k⟩ := transition_source_envelope (M:=M) hν hg he hn b.toNNReal
  have m (x : Phase n M) : MemLp (fun t => R t x) 2 (volume.restrict (Ioc a b)) := by
    apply (memLp_const (B x)).mono
      ((transition_source_measurable hν hg he).of_uncurry_right.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (k t (Ioc_subset_Icc_self (sub ht)) x).trans (le_abs_self _)
  have p (x : Phase n M) :
      (H x).re=(∫ t in Ioc a b, (w t).re*R t x) ∧
      (H x).im=(∫ t in Ioc a b, (w t).im*R t x) := by
    simpa only [mul_comm (R _ x)] using complex_pair_parts hw (m x)
  have r : MemLp (fun t => (w t).re) 2 (volume.restrict (Ioc a b)) := hw.re
  have i : MemLp (fun t => (w t).im) 2 (volume.restrict (Ioc a b)) := hw.im
  obtain ⟨mr,br⟩ := weighted_true_source (M:=M) hν hg he hn sub r
  obtain ⟨mi,bi⟩ := weighted_true_source (M:=M) hν hg he hn sub i
  have v : MemLp H 2 G := complex_from_parts (by simp_rw [fun x => (p x).1]; exact mr)
    (by simp_rw [fun x => (p x).2]; exact mi)
  refine ⟨v,?_⟩
  rw [complex_power_split v,complex_power_split hw,mul_add]
  simp_rw [fun x => (p x).1,fun x => (p x).2]
  exact add_le_add br bi


end
end SlabHeat3D
