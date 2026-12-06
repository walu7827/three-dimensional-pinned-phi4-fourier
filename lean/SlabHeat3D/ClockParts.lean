import SlabHeat3D.GeneratorPair
import SlabHeat3D.MovingSlope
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

theorem clock_fixed_derivative {f l : H} (p : OnGenerator ν g ε f l) {B r : ℝ} (hr : r<B) :
    HasDerivAt (fun u => F B u f) ((-N) • F B r l) r := by
  have a : HasDerivAt (fun u : ℝ => N*(B-u)) (-N) r := by
    simpa using ((hasDerivAt_id' r).const_sub B).const_mul N
  have b := generator_pair_derivative hν hg he hn p
    (show 0<N*(B-r) from mul_pos (by exact_mod_cast hn) (sub_pos.mpr hr))
  have e := (b.scomp r a).const_smul (N/V)
  rw [smul_comm] at e
  exact e

theorem clock_moving_derivative {Z : ℝ → H} {B r : ℝ} (hr : r<B)
    {v l : H} (z : HasDerivAt Z v r) (p : OnGenerator ν g ε (Z r) l) :
    HasDerivAt (fun u => F B u (Z u)) (F B r (v-N • l)) r := by
  rw [map_sub,map_smul,sub_eq_add_neg,←neg_smul]
  exact moving_slope (F B) (clock_functional_cont hν hg he hn B) z
    (clock_fixed_derivative hν hg he hn p hr)

theorem clock_read_cont {B : ℝ} {Z : ℝ → H} (z : ContinuousOn Z (Icc 0 B)) :
    ContinuousOn (fun r => K B (Z r) r) (Icc 0 B) := by
  simp_rw [←clock_functional_eq hν hg he hn]
  have a := (clock_functional_cont hν hg he hn B).comp_continuousOn (z.prodMk continuousOn_id)
  exact a

/-- Time integration by parts on the true slab. The time derivative and
the generator output need continuous representatives up to the endpoints.
The generator identity itself is used only in the open interval. -/
theorem clock_parts {B : ℝ} (hb : 0≤B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    (∫ r in (0:ℝ)..B, K B (D r-N • W r : H) r)=K B (Z B) B-K B (Z 0) 0 := by
  have c : ContinuousOn (fun r => D r-N • W r) (Icc 0 B) :=
    d.sub (continuousOn_const.smul w)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (clock_read_cont hν hg he hn z) ?_
    ((clock_read_cont hν hg he hn c).intervalIntegrable_of_Icc hb)
  intro r hr
  have a := clock_moving_derivative hν hg he hn hr.2 (dz r hr) (p r hr)
  simp_rw [clock_functional_eq] at a
  exact a

/-- Both terms carry the crossing factor n, including the initial endpoint. -/
theorem clock_parts_expanded {B : ℝ} (hb : 0≤B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    (∫ r in (0:ℝ)..B, K B (D r-N • W r : H) r)=
      N • ((V⁻¹) • (∫ x, (sigma x.2:ℂ)*(Z B) (momentumReverse x) ∂G)-
        (V⁻¹) • (∫ x, (R (N*B) x:ℂ)*(Z 0) (momentumReverse x) ∂G)) := by
  rw [clock_parts hν hg he hn hb z d w dz p]
  unfold clockPair truePair
  rw [sub_self,mul_zero,sub_zero,true_source_zero hν hg he,smul_sub,smul_smul,smul_smul,div_eq_mul_inv]


end
end SlabHeat3D
