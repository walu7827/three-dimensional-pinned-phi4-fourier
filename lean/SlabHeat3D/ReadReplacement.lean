import SlabHeat3D.GeneratorLimit
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
section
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
local notation "U" => unitRead (M:=M) hν hg he hn

theorem clock_replacement {B : ℝ} (hb : 0≤B) {Y₁ W E : ℝ → H}
    (w : ContinuousOn W (Icc 0 B)) (c : ContinuousOn (Y₁-W) (Icc 0 B))
    (d : MemLp E 2 (volume.restrict (Ioc 0 B)))
    (e : ∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, E r)=(Y₁-W) v-(Y₁-W) u) :
    ‖(∫ r in (0:ℝ)..B, K B (Y₁ r) r)-(∫ r in (0:ℝ)..B, K B (W r) r)‖^2 ≤
      2*timeEnergy n M B (Y₁-W)+2*B^2*timeEnergy n M B E := by
  have y : ContinuousOn Y₁ (Icc 0 B) := by
    simpa only [sub_add_cancel] using c.add w
  rw [←intervalIntegral.integral_sub
    ((clock_read_cont hν hg he hn y).intervalIntegrable_of_Icc hb)
    ((clock_read_cont hν hg he hn w).intervalIntegrable_of_Icc hb)]
  have b := clock_test_bound hν hg he hn hb c d e
  have a (r : ℝ) : K B ((Y₁-W) r) r=K B (Y₁ r) r-K B (W r) r := by
    simp only [←clock_functional_eq hν hg he hn,Pi.sub_apply,map_sub]
  simp_rw [a,intervalIntegral.integral_div] at b
  exact b
end

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} [∀ i, NeZero (M i)]
    {ν g : ℝ} {ε : ι → ℝ} {B : ℝ}
local notation "H" => (fun i => Lp ℂ 2 (gibbs (n i) (M i) ν g (ε i)))

theorem replacement_vanishes (hν : 0<ν) (hg : 0≤g) (hb : 0≤B) (hn : Tendsto n l atTop)
    {Y W E : ∀ i, ℝ → H i}
    (h : ∀ᶠ i in l, 0≤ε i ∧ ContinuousOn (W i) (Icc 0 B) ∧
      ContinuousOn (Y i-W i) (Icc 0 B) ∧
      MemLp (E i) 2 (volume.restrict (Ioc 0 B)) ∧
      (∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, E i r)=(Y i-W i) v-(Y i-W i) u))
    (a : Tendsto (fun i => timeEnergy (n i) (M i) B (Y i-W i)) l (𝓝 0))
    (b : Tendsto (fun i => timeEnergy (n i) (M i) B (E i)) l (𝓝 0))
    (w : Tendsto (fun i => ∫ r in (0:ℝ)..B, clockPair ν g (ε i) B (W i r) r) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in (0:ℝ)..B, clockPair ν g (ε i) B (Y i r) r) l (𝓝 0) := by
  have k := ((a.const_mul 2).add (b.const_mul (2*B^2))).sqrt
  simp only [mul_zero,add_zero,Real.sqrt_zero] at k
  have q : Tendsto (fun i => (∫ r in (0:ℝ)..B, clockPair ν g (ε i) B (Y i r) r)-
      (∫ r in (0:ℝ)..B, clockPair ν g (ε i) B (W i r) r)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ k
    filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi ni
    obtain ⟨he,c,d,m,e⟩ := hi
    simpa using Real.sqrt_le_sqrt (clock_replacement hν hg he ni hb c d m e)
  simpa only [sub_add_cancel,add_zero] using q.add w


end
end SlabHeat3D
