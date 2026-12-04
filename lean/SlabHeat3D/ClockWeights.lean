import SlabHeat3D.ClockPair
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

/-- L² approximation of the frequency weight is enough for a fixed input.
The right side contains the volume-normalized Gibbs norm of that input. -/
theorem clock_weight_bound {B : ℝ} (hb : 0≤B) {f : Phase n M → ℂ} (hf : MemLp f 2 G)
    {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Ioc 0 B))) :
    IntervalIntegrable (fun r => w r*K B f r) volume 0 B ∧
    ‖∫ r in (0:ℝ)..B, w r*K B f r‖^2 ≤
      (∫ r in (0:ℝ)..B, ‖w r‖^2)*testPower ν g ε f := by
  have a := (clock_pair_square hν hg he hn hf hb).1
  have m : MemLp (K B f) 2 (volume.restrict (Ioc 0 B)) :=
    (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr
      ((a.norm.pow 2).intervalIntegrable (μ:=volume) 0 B).1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hw.integrable_mul m),?_⟩
  have b := clock_pair_uniform hν hg he hn hf hb
  simp_rw [intervalIntegral.integral_of_le hb] at b ⊢
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  simp_rw [norm_mul]
  exact (real_pair_square hw.norm m.norm).trans
    (mul_le_mul_of_nonneg_left b (integral_nonneg fun _ => sq_nonneg _))

theorem clock_weight_error {B : ℝ} (hb : 0≤B) {f : Phase n M → ℂ} (hf : MemLp f 2 G)
    {u v : ℝ → ℂ} (hu : MemLp u 2 (volume.restrict (Ioc 0 B)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 B))) :
    ‖(∫ r in (0:ℝ)..B, u r*K B f r)-(∫ r in (0:ℝ)..B, v r*K B f r)‖^2 ≤
      (∫ r in (0:ℝ)..B, ‖u r-v r‖^2)*testPower ν g ε f := by
  rw [←intervalIntegral.integral_sub (clock_weight_bound hν hg he hn hb hf hu).1
    (clock_weight_bound hν hg he hn hb hf hv).1]
  simp_rw [←sub_mul]
  exact (clock_weight_bound hν hg he hn hb hf (hu.sub hv)).2


end
end SlabHeat3D
