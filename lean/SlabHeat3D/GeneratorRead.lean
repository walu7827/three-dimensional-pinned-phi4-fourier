import SlabHeat3D.ClockParts
import SlabHeat3D.SourcePower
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
local notation "S" => (fun x : Phase n M => sigma (Prod.snd x))
local notation "gen" => generator ν g ε 0
open Function
local notation "F" => clockFunctional (M:=M) hν hg he hn
local notation "N" => (n:ℝ)

/-- Per-volume reversed source read, without the outer clock factor. -/
def unitRead (B r : ℝ) : H →L[ℝ] ℂ :=
  V⁻¹ • (L (N*(B-r))).restrictScalars ℝ

local notation "U" => unitRead (M:=M) hν hg he hn

theorem unit_read_power (B r : ℝ) (f : H) :
    ‖U B r f‖^2≤(‖f‖^2/V)/(N+1) := by
  change ‖V⁻¹ • L (N*(B-r)) f‖^2≤_
  rw [functional_pair]
  exact normalized_pair_power hν hg he hn _ f

theorem unit_read_scale (B r : ℝ) (f : H) : K B f r=N • U B r f := by
  change (N/V) • P f (N*(B-r))=N • V⁻¹ • L (N*(B-r)) f
  rw [functional_pair,smul_smul,div_eq_mul_inv]

theorem unit_read_cont {B : ℝ} {Z : ℝ → H} (z : ContinuousOn Z (Icc 0 B)) :
    ContinuousOn (fun r => U B r (Z r)) (Icc 0 B) := by
  have a : N≠0 := by exact_mod_cast hn.ne'
  have b := (clock_read_cont hν hg he hn z).const_smul N⁻¹
  simp_rw [unit_read_scale hν hg he hn,inv_smul_smul₀ a] at b
  exact b

/-- Divide (212) by n before bounding the two endpoints. -/
theorem generator_read {B : ℝ} (hb : 0≤B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    (∫ r in (0:ℝ)..B, K B (W r) r)=
      (∫ r in (0:ℝ)..B, U B r (D r))-(U B B (Z B)-U B 0 (Z 0)) := by
  have a : N≠0 := by exact_mod_cast hn.ne'
  have e := clock_parts hν hg he hn hb z d w dz p
  have k (r : ℝ) : K B (D r-N • W r : H) r=N • (U B r (D r)-K B (W r) r) := by
    rw [unit_read_scale hν hg he hn,unit_read_scale hν hg he hn,map_sub,map_smul]
  simp_rw [k] at e
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub
    ((unit_read_cont hν hg he hn d).intervalIntegrable_of_Icc hb)
    ((clock_read_cont hν hg he hn w).intervalIntegrable_of_Icc hb),
    unit_read_scale hν hg he hn B B,unit_read_scale hν hg he hn B 0,←smul_sub] at e
  have b := congrArg (fun x : ℂ => N⁻¹ • x) e
  simp only [inv_smul_smul₀ a] at b
  rw [←b]
  abel


end
end SlabHeat3D
