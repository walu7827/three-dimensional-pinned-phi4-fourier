import SlabHeat3D.SourceFunctional
import SlabHeat3D.DiagonalTesting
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
local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "K" => clockPair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn
local notation "H" => Lp ℂ 2 G
local notation "Y" => sourceVector (M:=M) hν hg he hn
local notation "L" => sourceFunctional (M:=M) hν hg he hn

omit hν hg he hn in
theorem test_power_lp (f : H) : testPower ν g ε f=‖f‖^2/V := by
  unfold testPower
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]


def clockFunctional (B t : ℝ) : H →L[ℝ] ℂ :=
  ((n:ℝ)/V) • (L ((n:ℝ)*(B-t))).restrictScalars ℝ

local notation "F" => clockFunctional (M:=M) hν hg he hn

theorem clock_functional_eq (B t : ℝ) (f : H) : F B t f=K B f t := by
  change ((n:ℝ)/V) • L ((n:ℝ)*(B-t)) f=_
  rw [functional_pair]
  rfl

theorem clock_functional_cont (B : ℝ) :
    Continuous (fun p : H × ℝ => F B p.2 p.1) := by
  simp_rw [clock_functional_eq]
  have a : Continuous (fun p : H × ℝ => (p.1,(n:ℝ)*(B-p.2))) :=
    continuous_fst.prodMk (continuous_const.mul (continuous_const.sub continuous_snd))
  unfold clockPair
  have k := (moving_pair_cont (M:=M) hν hg he hn).comp a
  simp only [Function.comp_def] at k
  exact continuous_const.smul k

/-- Round 24 (212), first estimate for a Gibbs L²-valued H¹ test in
its continuous representative. The right side uses the slab volume. -/
theorem clock_test_bound {B : ℝ} (hb : 0≤B) {Z D : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : MemLp D 2 (volume.restrict (Ioc 0 B)))
    (h : ∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, D r)=Z v-Z u) :
    ‖∫ r in (0:ℝ)..B, K B (Z r) r‖^2 ≤
      2*(∫ r in (0:ℝ)..B, ‖Z r‖^2/V)+2*B^2*(∫ r in (0:ℝ)..B, ‖D r‖^2/V) := by
  have a (f : H) : (∫ r in (0:ℝ)..B, ‖F B r f‖^2) ≤ ‖f‖^2/V := by
    simp_rw [clock_functional_eq]
    exact (clock_pair_uniform hν hg he hn (Lp.memLp f) hb).trans_eq (test_power_lp _)
  have k := diagonal_square hb (clock_functional_cont hν hg he hn B) a z d h
  simp_rw [clock_functional_eq] at k
  exact k

theorem smooth_clock_test {B : ℝ} (hb : 0≤B) {Z D : ℝ → H}
    (d : ContinuousOn D (Icc 0 B)) (h : ∀ r ∈ Icc 0 B, HasDerivAt Z (D r) r) :
    ‖∫ r in (0:ℝ)..B, K B (Z r) r‖^2 ≤
      2*(∫ r in (0:ℝ)..B, ‖Z r‖^2/V)+2*B^2*(∫ r in (0:ℝ)..B, ‖D r‖^2/V) := by
  have z : ContinuousOn Z (Icc 0 B) := fun r hr => (h r hr).continuousAt.continuousWithinAt
  apply clock_test_bound hν hg he hn hb z (segment_l2 hb d)
  intro u v hu huv hv
  have sub := Icc_subset_Icc hu hv
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((d.mono sub).intervalIntegrable_of_Icc huv)
  rw [uIcc_of_le huv]
  exact fun r hr => h r (sub hr)


end
end SlabHeat3D
