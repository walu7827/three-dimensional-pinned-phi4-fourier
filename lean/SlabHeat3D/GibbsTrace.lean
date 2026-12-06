import SlabHeat3D.SourceTrace
import SlabHeat3D.PropagatedSource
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
def trueSource (ν g ε t : ℝ) :=
  equilibriumTransition (n:=n) (M:=M) ν g ε t (fun x => sigma x.2)

local notation "R" => trueSource (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

omit hn in
theorem transition_source_measurable :
    Measurable (Function.uncurry R) := by
  let d := fun p : (ℝ × Phase n M) × BathSample M => (p.1.1,p.1.2,p.2)
  have a : Measurable d := by unfold d; fun_prop
  have b := equilibriumSourceAt_measurable (n:=n) (M:=M) hν hg he
  have m := b.comp a
  have k := (m.stronglyMeasurable.integral_prod_right' (ν:=bathLaw M)).measurable
  simp only [Function.comp_def,Function.uncurry,d] at k
  exact k

theorem transition_source_envelope (T : ℝ≥0) :
    ∃ B : Phase n M → ℝ, MemLp B 2 G ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖R t x‖≤B x := by
  obtain ⟨C,hC,h⟩ := conditional_source_bound (M:=M) hν hg he hn T
  let B := fun x : Phase n M => 4*C*Real.exp (energy ν g ε x/4)
  have m : Continuous B :=
    continuous_const.mul (((smooth_energy ν g ε).continuous.div_const 4).rexp)
  refine ⟨B,(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ?_,?_⟩
  · apply ((gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg he (θ:=1/2)
      (by norm_num)).const_mul ((4*C)^2)).congr
    filter_upwards with x
    unfold B
    rw [mul_pow (4*C),←Real.exp_nat_mul]
    push_cast
    rw [show 2*(energy ν g ε x/4)=1/2*energy ν g ε x by ring]
  · intro t ht x
    have a := (h x 0 (by norm_num) t ht).2
    have b : 1+energy ν g ε x ≤ 4*Real.exp (energy ν g ε x/4) := by
      linarith [Real.add_one_le_exp (energy ν g ε x/4)]
    exact a.trans ((mul_le_mul_of_nonneg_left b hC).trans_eq (by unfold B; ring))

theorem gibbs_trace_square {f : Phase n M → ℝ} (hf : MemLp f 2 G) (T : ℝ≥0) :
    Continuous (fun t => ∫ x, R t x*f x ∂G) ∧
    (∫ t in (0:ℝ)..(T:ℝ), (∫ x, R t x*f x ∂G)^2) ≤ area M*(∫ x, f x^2 ∂G) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have p : MeasurePreserving (Prod.fst : Ω → Phase n M) μ₀ G := measurePreserving_fst
  have i := hf.comp_measurePreserving p
  have e (t : ℝ) : (∫ x, R t x*f x ∂G)=∫ z, A t z*(f ∘ Prod.fst) z ∂μ₀ := by
    have k : Integrable (fun z => A t z*(f ∘ Prod.fst) z) μ₀ :=
      (equilibrium_source_memLp hν hg he hn t).integrable_mul i
    unfold preparedLaw
    rw [integral_prod _ k]
    simp only [Function.comp_apply,integral_mul_const]
    rfl
  simp_rw [e]
  refine ⟨source_trace_cont hν hg he hn i,?_⟩
  have b := source_trace_square hν hg he hn i T
  have a := p.hasLaw.integral_comp hf.integrable_sq.aestronglyMeasurable
  rw [←a]
  exact b


end
end SlabHeat3D
