import SlabHeat3D.GradeVectors
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "P" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "N" => (n:ℝ)
local notation "v" => realTrial hν hg he
variable (hn : 0<n)

include hν hg he hn in
theorem real_generator_adjoint {a b : Ph → ℝ} (ha : HasTemperateGrowth a) (hb : HasTemperateGrowth b) :
    (∫ x, a x*L b x ∂G)=∫ x,L (a ∘ momentumReverse) (momentumReverse x)*b x ∂G := by
  have h := physical_transit_core_adjoint hν hg he hn ha hb
  have c : -N≠0 := neg_ne_zero.mpr (by exact_mod_cast hn.ne')
  apply mul_left_cancel₀ c
  rw [←integral_const_mul,←integral_const_mul]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

include hν hg he hn in
theorem generator_no_deep_return {d : ℕ} {a : Ph → ℝ} (ha : Pol (d+4) a)
    (m : v ha.temperate ∈ Q (d+2)) :
    v (physical_generator_degree ν g ε 0 ha).temperate ∈ (P d)ᗮ := by
  apply (real_trial_orthogonal hν hg he _).mpr
  intro b hb
  rw [real_generator_adjoint hν hg he hn hb.temperate ha.temperate]
  apply (real_trial_orthogonal hν hg he ha.temperate).mp m.2
  let j := momentumReversalLinear n M
  exact (physical_generator_degree ν g ε 0 (hb.comp_linear j)).comp_linear j

/- The exact descent pairing has the opposite sign from the ascent.
The lower test need not itself be orthogonal to earlier grades. -/
include hν hg he hn in
theorem generator_descent_pair {d : ℕ} {a b : Ph → ℝ} (ha : Pol (d+2) a)
    (m : v ha.temperate ∈ Q d) (hb : Pol d b) :
    (∫ x, b x*L a x ∂G)=ε*(∫ x, quarticAscent b x*a x ∂G) := by
  let j := momentumReversalLinear n M
  let f := (generator ν g 0 0 (b ∘ momentumReverse)) ∘ momentumReverse
  have q : Pol d f := (physical_harmonic_generator_degree ν g 0 (hb.comp_linear j)).comp_linear j
  have o := (real_trial_orthogonal hν hg he ha.temperate).mp m.2 f q
  have e (x : Ph) : L (b ∘ momentumReverse) (momentumReverse x)*a x=
      f x*a x+ε*(quarticAscent b x*a x) := by
    rw [physical_generator_quartic_split,quartic_ascent_reversal hb.temperate]
    dsimp only [f,Function.comp_apply]
    ring
  rw [real_generator_adjoint hν hg he hn hb.temperate ha.temperate]
  simp_rw [e]
  rw [integral_add (f:=fun x => f x*a x) (g:=fun x => ε*(quarticAscent b x*a x))
    (physical_temperate_integrable hν hg he (q.temperate.mul ha.temperate)).1
    ((physical_temperate_integrable hν hg he
      ((physical_quartic_ascent_degree hb).temperate.mul ha.temperate)).1.const_mul ε),
    o,zero_add,integral_const_mul]

end
end SlabHeat3D
