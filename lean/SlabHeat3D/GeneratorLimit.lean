import SlabHeat3D.GeneratorCost
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem crossing_power_zero {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop)
    {f : ι → ℂ} {C : ℝ} (h : ∀ᶠ i in l, ‖f i‖^2 ≤ C/((n i:ℝ)+1)) :
    Tendsto f l (𝓝 0) := by
  have nr : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have t : Tendsto (fun i => (n i:ℝ)+1) l atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) nr
  have b : Tendsto (fun i => Real.sqrt (C/((n i:ℝ)+1))) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C) |>.div_atTop t).sqrt
  apply squeeze_zero_norm' _ b
  filter_upwards [h] with i hi
  simpa using Real.sqrt_le_sqrt hi

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} [∀ i, NeZero (M i)]
    {ν g : ℝ} {ε : ι → ℝ} {B : ℝ}
local notation "H" => (fun i => Lp ℂ 2 (gibbs (n i) (M i) ν g (ε i)))

theorem generator_read_vanishes (hν : 0<ν) (hg : 0≤g) (hb : 0<B) (hn : Tendsto n l atTop)
    {Z D W : ∀ i, ℝ → H i} {C : ℝ}
    (h : ∀ᶠ i in l, 0≤ε i ∧
      ContinuousOn (Z i) (Icc 0 B) ∧ ContinuousOn (D i) (Icc 0 B) ∧
      ContinuousOn (W i) (Icc 0 B) ∧
      (∀ r ∈ Ioo 0 B, HasDerivAt (Z i) (D i r) r) ∧
      (∀ r ∈ Ioo 0 B, OnGenerator ν g (ε i) (Z i r) (W i r)) ∧
      timeEnergy (n i) (M i) B (Z i) ≤ C ∧ timeEnergy (n i) (M i) B (D i) ≤ C) :
    Tendsto (fun i => ∫ r in (0:ℝ)..B, clockPair ν g (ε i) B (W i r) r) l (𝓝 0) := by
  apply crossing_power_zero hn (C:=3*(B*C+2*((2*C+2*B^2*C)/B)))
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi ni
  obtain ⟨he,z,d,w,dz,p,u,v⟩ := hi
  apply (generator_h1_bound hν hg he ni hb z d w dz p).trans
  gcongr


end
end SlabHeat3D
