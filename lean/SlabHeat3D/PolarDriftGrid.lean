import SlabHeat3D.BareFrozenCommutator
import SlabHeat3D.SpatialDistance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

def polarPeriodic (ν : ℝ) : Mat :=
  fromBlocks 0 (complexStiffness (bareRoot ν n M)) (-complexStiffness (bareRoot ν n M)) 0

theorem polar_drift_entry (ν : ℝ) (x : PacketPoint) (i j : Bool) :
    barePolarDrift ν x i j=if i=j then 0 else
      if i then -(bareFrequency ν x:ℂ) else (bareFrequency ν x:ℂ) := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  cases i <;> cases j <;>
    simp only [barePolarDrift,smul_apply,smul_eq_mul,sub_apply,bareProjector,of_apply,energyPolar,
      Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,map_div₀,map_neg,map_one,
      Complex.conj_I,Complex.conj_ofReal,div_mul_div_comm,e] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem polar_drift_cont (ν : ℝ) : Continuous (barePolarDrift ν) := by
  unfold barePolarDrift
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (dispersion_cont ν))).neg.smul
    continuous_const

theorem polar_drift_reverse (ν : ℝ) (x : PacketPoint) :
    (barePolarDrift ν (reverseWave x))ᵀ=(barePolarDrift ν x)ᴴ := by
  ext i j
  cases i <;> cases j <;> simp [polar_drift_entry,reverse_frequency]

theorem polar_drift_grid (p : 0<ν) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (polarPeriodic ν *ᵥ v) k i=∑ j,barePolarDrift ν (gridPoint 0 k) i j*gridPair v k j := by
  cases i <;> simp only [polarPeriodic,fromBlocks_mulVec,gridPair,energyIndex,Bool.false_eq_true,
    Bool.true_eq_false,if_true,if_false,Fintype.sum_bool,polar_drift_entry,zero_mulVec,
    zero_add,add_zero,neg_mulVec,zero_mul,neg_mul,Sum.elim_inl,Sum.elim_inr]
  · exact bare_root_fourier p _ _
  · simpa [gridTransform,neg_mul] using congrArg Neg.neg
      (bare_root_fourier p (fun i => v (.inl i)) k)

theorem polar_spatial_distance (p : 0<ν) (P : SpatialPolynomial) {δ : ℝ} (d : 0≤δ)
    (b : ∀ x i j,‖barePolarDrift ν x i j-slabSymbol P.terms x i j‖≤δ) :
    hsDistance (polarPeriodic (n:=n) (M:=M) ν) P.matrix≤Real.sqrt 2*(2*δ) :=
  spatial_distance _ _ d (spatial_grid_error _ _ (polar_drift_grid p) P d b)

end
end SlabHeat3D
