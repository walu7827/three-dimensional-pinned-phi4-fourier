import SlabHeat3D.Matrix197Paths
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ

/-- Commute the fixed finite-dimensional reading through the actual
weighted time integral, before simplifying its integrand. -/
theorem through_layer197 (V : Mat) {r : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Icc (0:ℝ) r))) (X : ComplexSlots J (k+3)) :
    return197 V true (Equiv.refl _) (layerIntegral V r f X)=
      ∫ t in Icc (0:ℝ) r,f t • return197 V true (Equiv.refl _) (propagateSlots V t X) := by
  have i : Integrable (fun t => f t • propagateSlots V t X)
      (volume.restrict (Icc (0:ℝ) r)) :=
    integrable_pi_iff.mpr fun v =>
      (weighted_cont_mem hf (propagate_continuous V X v)).integrable (by norm_num)
  let L := LinearMap.toContinuousLinearMap (return197 (k:=k) V true (Equiv.refl _))
  refine (L.integral_comp_comm i).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  exact L.map_smul _ _

variable (V : Matrix (Site n M) (Site n M) ℝ) (B ξ : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "R₀" => growingWindows B n
local notation "w" => paperWeights (growingWindows B n) (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

/-- Sum of the surviving labelled terms, with both factors of the
normalization explicit. The integral retains the original complex weight. -/
theorem return_integral197 (j : ℕ) (hj : 0<j) :
    (∑ q,return197 (k:=layerPred j) V true (Equiv.refl _) (v191 V B ξ x (j+1) q))=
      z • (-(z^j • (∫ t in Icc (0:ℝ) (R₀ j),w j t •
        action197 (k:=layerPred j) V t true (layerY V R₀ w x j)))) := by
  have hw := paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) j
  change (∑ q,return197 V true (Equiv.refl _)
    (z • layerIntegral V (R₀ j) (w j) (u191 V B ξ x j q)))=_
  simp_rw [map_smul]
  rw [←Finset.smul_sum,←map_sum,←layer_sum V hw,through_layer197 V hw]
  congr 1
  rw [←integral_smul,←integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  rw [return_paths197 V B ξ x j hj,smul_neg,smul_comm]

end
end SlabHeat3D.EulerSum
