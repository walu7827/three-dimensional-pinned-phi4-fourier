import SlabHeat3D.ChartReplacement
import SlabHeat3D.DegreeBudget
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs

theorem hartree_chart_action (z : J → ℂ) :
    cLength (complexChart U *ᵥ z)≤forwardCost ν 1*cLength z :=
  coeff_of_square (zero_le_one.trans (forward_cost_one oneSpring))
    (array_bound_complex (physical_chart_bound hν oneSpring he hs) z)

private theorem bare_frequency_bound (x : PacketPoint) (hp : 0<ν) :
    bareFrequency ν x≤forwardCost ν 1 := by
  have b (y : WaveCircle) : -1≤(fourier 1 y).re := by
    have e := Complex.abs_re_le_norm (fourier 1 y)
    rw [show ‖fourier 1 y‖=1 from Circle.norm_coe _] at e
    exact (abs_le.mp e).1
  have c : 1≤forwardCost ν 1 := forward_cost_one oneSpring
  apply le_of_sq_le_sq _ (zero_le_one.trans c)
  rw [bare_frequency_square hp,limitingNormalMass]
  refine le_trans (b:=forwardCost ν 1) ?_ (by nlinarith only [c])
  unfold forwardCost
  linarith only [sq_nonneg ν,b x.2.1,b x.2.2.1,b x.2.2.2]

include hν in
theorem bare_chart_action (z : J → ℂ) :
    cLength (complexChart (bareRoot ν n M) *ᵥ z)≤forwardCost ν 1*cLength z := by
  have c : 1≤forwardCost ν 1 := forward_cost_one oneSpring
  apply coeff_of_square (zero_le_one.trans c)
  change cMass _≤_
  apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
  rw [←grid_pair_energy,mul_left_comm (slabVolume n M),←grid_pair_energy,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  change cMass (gridPair (fun a => ∑ b,(chartEntry (bareRoot ν n M) a b:ℂ)*z b) k)≤_
  rw [cMass,cMass,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [bare_chart_multiplier hν,←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [bareSymbol,ite_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  rw [←ite_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split
  · simpa using c
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bare_frequency_pos hν _)]
    exact bare_frequency_bound _ hν

end
end SlabHeat3D
