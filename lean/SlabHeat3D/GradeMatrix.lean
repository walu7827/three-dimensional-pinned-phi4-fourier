import SlabHeat3D.GeneratorBands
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
local notation "R" => Lp ℝ 2 G
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
variable (hn : 0<n)

theorem grade_pair {d : ℕ} {y : R} (hy : y ∈ Q d) (x : R) :
    ⟪y,π₁ d x⟫_ℝ=⟪y,x⟫_ℝ := by
  have a : x-π₁ d x ∈ (Q d)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have e := Submodule.inner_right_of_mem_orthogonal hy a
  rw [inner_sub_right] at e
  exact (sub_eq_zero.mp e).symm

include hn in
theorem adjacent_blocks_skew {d : ℕ} {a b : Ph → ℝ} (ha : Pol (d+4) a) (hb : Pol (d+2) b)
    (ma : v ha.temperate ∈ Q (d+2)) (mb : v hb.temperate ∈ Q d) :
    ⟪v hb.temperate,π₁ d (v (physical_trial_generator_temperate ν g ε 0 ha.temperate))⟫_ℝ=
      -⟪v ha.temperate,π₁ (d+2) (v (physical_trial_generator_temperate ν g ε 0 hb.temperate))⟫_ℝ := by
  rw [grade_pair hν hg he mb,grade_pair hν hg he ma,real_inner_comm _ (v ha.temperate),
    real_trial_inner,real_trial_inner,generator_descent_pair hν hg he hn ha ma hb]
  have q := physical_harmonic_generator_degree ν g 0 hb
  have o := (real_trial_orthogonal hν hg he ha.temperate).mp ma.2 _ q
  have e (x : Ph) : L b x*a x=generator ν g 0 0 b x*a x-ε*(quarticAscent b x*a x) := by
    rw [physical_generator_quartic_split]; ring
  simp_rw [e]
  rw [integral_sub (f:=fun x => generator ν g 0 0 b x*a x) (g:=fun x => ε*(quarticAscent b x*a x))
    (physical_temperate_integrable hν hg he (q.temperate.mul ha.temperate)).1
    ((physical_temperate_integrable hν hg he
      ((physical_quartic_ascent_degree hb).temperate.mul ha.temperate)).1.const_mul ε),
    o,integral_const_mul,zero_sub,neg_neg]

include hn in
theorem real_generator_congr {a b : Ph → ℝ} (ha : HasTemperateGrowth a) (hb : HasTemperateGrowth b)
    (e : v ha=v hb) :
    v (physical_trial_generator_temperate ν g ε 0 ha)=
      v (physical_trial_generator_temperate ν g ε 0 hb) := by
  have r : a=ᵐ[G] b := by
    have p : (v ha : Ph → ℝ)=ᵐ[G] a := (physical_trial_L2 hν hg he ha).coeFn_toLp
    rw [e] at p
    exact p.symm.trans (physical_trial_L2 hν hg he hb).coeFn_toLp
  have m {f : Ph → ℝ} (h : HasTemperateGrowth f) :
      ⟪v h,v (physical_trial_generator_temperate ν g ε 0 ha)-
        v (physical_trial_generator_temperate ν g ε 0 hb)⟫_ℝ=0 := by
    rw [inner_sub_right,real_trial_inner,real_trial_inner,
      real_generator_adjoint hν hg he hn h ha,real_generator_adjoint hν hg he hn h hb]
    apply sub_eq_zero.mpr
    apply integral_congr_ae
    filter_upwards [r] with x hx
    rw [hx]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,m,m,sub_self]

end
end SlabHeat3D
