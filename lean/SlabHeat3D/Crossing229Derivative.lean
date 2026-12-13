import SlabHeat3D.Crossing229Storage
import SlabHeat3D.NativePositionCovariance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "Y" => hartreeState U U⁻¹

private theorem potential_deriv229 (ν ε : ℝ) (v : Field n M) {q : ℝ → Field n M}
    {p : Field n M} {t : ℝ} (h : HasDerivAt q p t) :
    HasDerivAt (fun r => potential229 ν ε v (q r) (q r)) (2*potential229 ν ε v (q t) p) t := by
  have d i := hasDerivAt_pi.mp h i
  have j (w : ℝ) {f : ℝ → ℝ} {z : ℝ} (a : HasDerivAt f z t) :
      HasDerivAt (fun r => w*f r*f r) (2*(w*f t*z)) t := by
    convert (a.const_mul w).mul a using 1
    ring
  simp only [potential229,slab_incidence_apply,mul_add,mul_sum]
  exact (HasDerivAt.fun_sum (u:=univ) (fun i _ => j _ (d i))).add
    (HasDerivAt.fun_sum (u:=univ) (fun e _ =>
      j _ ((d (slabBondEnds e).2).sub (d (slabBondEnds e).1))))

private theorem kinetic_deriv229 {p : ℝ → Field n M} (f : Field n M) {t : ℝ}
    (h : HasDerivAt p (fun i => -f i-friction i*p t i) t) :
    HasDerivAt (fun r => ∑ i : I,weight229 i.1*p r i^2)
      (-2*((fun i : I => weight229 i.1*p t i) ⬝ᵥ f + power229 (p t))) t := by
  simp only [dotProduct,power229,←sum_add_distrib,mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pi.mp h i).pow 2).const_mul (weight229 i.1) using 1
  ring

/-- R25 (228), differentiated on the deterministic impulse evolution.
The on-site correction is layer dependent. Dissipation is kept at both
end faces and all axial bonds contribute to the physical current. -/
theorem energy_deriv229 (x : Phase n M) (t : ℝ) :
    HasDerivAt (fun r => storage229 ν ε C (Y r x).1 (Y r x).2)
      (-flow229 (Y t x).1 (Y t x).2/n-power229 (Y t x).2) t := by
  have d := physical_hartree_state_derivative hν zero_le_one he hs x t
  dsimp only at d
  have a := kinetic_deriv229 (K *ᵥ (Y t x).1) d.snd
  have b := potential_deriv229 ν ε C d.fst
  have w := work229 ν ε C (Y t x).1 (Y t x).2
  change _ - _ ⬝ᵥ (K *ᵥ (Y t x).1) = _ at w
  convert (a.add b).div_const 2 using 1
  linear_combination -w

end
end SlabHeat3D
