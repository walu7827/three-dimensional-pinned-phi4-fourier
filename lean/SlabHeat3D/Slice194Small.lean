import SlabHeat3D.Slice194Cross
import SlabHeat3D.Slice194Lower
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "O" => physicalGrade p zero_le_one a U
local notation "D" => (L+1+1:ℕ)
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Sm" => ε*Real.exp (2*gradeExponent ν 1*((((L+1+1):ℕ):ℝ)+1)^4)≤1/10
local notation "F" => driftCost ν 1
local notation "Pr" => lowSlice194 p a s
open Fin.CommRing
local notation "Main" => fun (K : ComplexSlots (SlabCoord (Site n M)) (L+1+1)) i => energyAppellTensor U γ (headSlices K i)
local notation "Bnd" => lowBounds194 p a s
local notation "Pair" => slicePair U γ

def crossCost194 (ν : ℝ) (L : ℕ) :=
  (1+2*((L+1+1:ℕ):ℝ))*driftCost ν 1*testCost194 ν L*Real.sqrt (8+8*((L+1:ℕ):ℝ))

theorem cross_cost_pos194 (ν : ℝ) (L : ℕ) : 0≤crossCost194 ν L := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  unfold crossCost194 testCost194
  positivity

theorem small_cross194 (sm : Sm) {H K : Z}
    (hh : ∀ σ t,H (slotPerm σ t)=H t) (hk : ∀ σ t,K (slotPerm σ t)=K t)
    {b c : ℝ} (bp : 0≤b) (cp : 0≤c)
    (proj : projection194 p a s K (ε*b))
    (slice : (∑ i,∫ x,‖Pr K i x‖^2 ∂γ)/V≤8*(ε*c)^2) :
    ‖(∫ x,conj (O H x)*equilibriumAction ν 1 ε (O K) x ∂γ)-
      (D:ℂ)^2*Pair (Main H) (Main K)‖/V≤
      ε^2*(crossCost194 ν L*(b+c))*layerSize H := by
  have vp : 0<V := slab_volume_pos
  let r := Real.sqrt (8+8*((L+1:ℕ):ℝ))*(ε*(b+c))*Real.sqrt V
  have rp : 0≤r := by unfold r; positivity
  have low : Bnd K r := by
    unfold lowBounds194 r
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt vp.le]
    constructor
    · refine ((div_le_iff₀ vp).mp slice).trans (mul_le_mul_of_nonneg_right ?_ vp.le)
      exact mul_le_mul (le_add_of_nonneg_right (by positivity))
        (pow_le_pow_left₀ (mul_nonneg a cp)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left bp) a) 2) (sq_nonneg _) (by positivity)
    · refine ((div_le_iff₀ vp).mp proj.2.2.2).trans (mul_le_mul_of_nonneg_right ?_ vp.le)
      exact mul_le_mul (le_add_of_nonneg_left (by norm_num))
        (pow_le_pow_left₀ (mul_nonneg a bp)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right cp) a) 2) (sq_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right (cross_bound194 p a s sm hh hk rp low) vp.le).trans_eq ?_
  unfold r crossCost194 layerSize
  rw [←mul_div_assoc,div_eq_div_iff (ne_of_gt vp) (Real.sqrt_pos.mpr vp).ne']
  linear_combination (1+2*(D:ℝ))*F*testCost194 ν L*cLength H*
    Real.sqrt (8+8*((L+1:ℕ):ℝ))*ε^2*(b+c)*Real.sq_sqrt vp.le

end
end SlabHeat3D.EulerSum
