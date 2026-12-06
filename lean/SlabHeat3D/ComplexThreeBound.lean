import SlabHeat3D.StationaryThreeBound
import SlabHeat3D.InheritedMass
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "V" => slabVolume n M

def threeSignal (B : Mat) (b : I → ℝ → ℂ) (x : J × J × J) (s : ℝ) :=
  ∑ i,(initialThree B i x s:ℂ)*b i s

theorem three_signal_integrable (B : Mat) {b : Site n M → ℝ → ℂ}
    (hb : ∀ i,MemLp (b i) 2 μ) (x : J × J × J) : Integrable (threeSignal B b x) μ := by
  apply integrable_finset_sum; intro i _
  exact IntegrableOn.continuousOn_mul (Complex.continuous_ofReal.comp
    (initial_three_cont B i x)).continuousOn ((hb i).integrable (by norm_num)) isCompact_Icc

theorem complex_three_bound (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : Site n M → ℝ → ℂ} (hb : ∀ i,MemLp (b i) 2 μ) :
    cMass (fun x => ∫ s,threeSignal U b x s ∂μ)≤
      12*(C*(1/ν^2)^2)*(∫ s,cMass (fun i => b i s) ∂μ) := by
  have re (i : I) : MemLp (fun s => (b i s).re) 2 μ := (hb i).re
  have im (i : I) : MemLp (fun s => (b i s).im) 2 μ := (hb i).im
  have er (x : J × J × J) :
      (∫ s,threeSignal U b x s ∂μ).re =
        ∫ s,weightedFeature (fun i t => (b i t).re) (initialThree U) x s ∂μ := by
    change Complex.reCLM _=_
    rw [←Complex.reCLM.integral_comp_comm (three_signal_integrable U hb x)]
    apply integral_congr_ae; filter_upwards with s
    change (threeSignal U b x s).re=_
    simp only [threeSignal,Complex.re_sum,Complex.re_ofReal_mul,weightedFeature]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ei (x : J × J × J) :
      (∫ s,threeSignal U b x s ∂μ).im =
        ∫ s,weightedFeature (fun i t => (b i t).im) (initialThree U) x s ∂μ := by
    change Complex.imCLM _=_
    rw [←Complex.imCLM.integral_comp_comm (three_signal_integrable U hb x)]
    apply integral_congr_ae; filter_upwards with s
    change (threeSignal U b x s).im=_
    simp only [threeSignal,Complex.im_sum,Complex.im_ofReal_mul,weightedFeature]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [c_mass_parts,legMass,er,ei]
  rw [integral_add (integrable_finset_sum _ (fun i _ => (re i).integrable_sq))
    (integrable_finset_sum _ (fun i _ => (im i).integrable_sq)),mul_add]
  exact add_le_add (stationary_three_bound hν hg he hs hR hc decay re)
    (stationary_three_bound hν hg he hs hR hc decay im)
end
end SlabHeat3D
