import SlabHeat3D.ComplexWindow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε

/-- Bilinear momentum-reversed pairing, before the volume division. -/
def truePair (ν g ε : ℝ) (f : Phase n M → ℂ) (t : ℝ) :=
  ∫ x, (trueSource ν g ε t x:ℂ)*f (momentumReverse x) ∂gibbs n M ν g ε

local notation "P" => truePair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem true_source_l2 (t : ℝ) : MemLp (R t) 2 G := by
  obtain ⟨B,m,h⟩ := transition_source_envelope (M:=M) hν hg he hn t.toNNReal
  have e : R t=R (t.toNNReal:ℝ) := by
    funext x
    simp only [trueSource,equilibriumTransition,microPath,Real.toNNReal_coe]
  rw [e]
  refine m.mono (transition_source_measurable hν hg he).of_uncurry_left.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (h _ ⟨by positivity,le_rfl⟩ x).trans (le_abs_self _)

theorem reversed_trace {f : Phase n M → ℂ} (hf : MemLp f 2 G) (T : ℝ≥0) :
    Continuous (P f) ∧ (∫ t in (0:ℝ)..(T:ℝ), ‖P f t‖^2) ≤ area M*(∫ x, ‖f x‖^2 ∂G) := by
  have p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  let g' := f ∘ momentumReverse
  have m : MemLp g' 2 G := hf.comp_measurePreserving p
  have i : MemLp (fun x => (g' x).re) 2 G := m.re
  have j : MemLp (fun x => (g' x).im) 2 G := m.im
  obtain ⟨a,b⟩ := gibbs_trace_square hν hg he hn i T
  obtain ⟨c,d⟩ := gibbs_trace_square hν hg he hn j T
  have u (t : ℝ) : (P f t).re=(∫ x, R t x*(g' x).re ∂G) ∧
      (P f t).im=(∫ x, R t x*(g' x).im ∂G) :=
    complex_pair_parts m (true_source_l2 hν hg he hn t)
  have v : Continuous (P f) := by
    rw [show P f=fun t => ((P f t).re:ℂ)+((P f t).im:ℂ)*Complex.I from
      funext fun t => (Complex.re_add_im _).symm]
    simp_rw [fun t => (u t).1,fun t => (u t).2]
    exact (Complex.continuous_ofReal.comp a).add ((Complex.continuous_ofReal.comp c).mul continuous_const)
  refine ⟨v,?_⟩
  have e : (∫ x, ‖g' x‖^2 ∂G)=(∫ x, ‖f x‖^2 ∂G) :=
    p.hasLaw.integral_comp ((hf.aestronglyMeasurable.norm).pow 2)
  have k (t) : ‖P f t‖^2=(P f t).re^2+(P f t).im^2 := by
    linarith [Complex.sq_norm_sub_sq_re (P f t)]
  rw [←e,complex_power_split m,mul_add]
  simp_rw [k,fun t => (u t).1,fun t => (u t).2]
  rw [intervalIntegral.integral_add ((a.pow 2).intervalIntegrable ..) ((c.pow 2).intervalIntegrable ..)]
  exact add_le_add b d


end
end SlabHeat3D
