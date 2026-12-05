import SlabHeat3D.NativeRecordLimit
import SlabHeat3D.NativeHartreeEnergy
import SlabHeat3D.ForcedPropagator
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
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
/-- Native drift. Setting the damping vector to zero retains the full
periodic stiffness on the same set of sites. -/
def shortDrift (H : Root) (g : I → ℝ) : RM :=
  Matrix.fromBlocks 0 1 (-H) (-Matrix.diagonal g)

theorem short_drift_q (H : Root) (g : I → ℝ) (x : J → ℝ) (i : I) :
    (shortDrift H g *ᵥ x) (.inl i)=x (.inr i) := by
  simp [shortDrift,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]

theorem short_drift_p (H : Root) (g : I → ℝ) (x : J → ℝ) (i : I) :
    (shortDrift H g *ᵥ x) (.inr i)=
      -(H *ᵥ (fun j => x (.inl j))) i-g i*x (.inr i) := by
  simp [shortDrift,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.diagonal_apply,
    ite_mul,sub_eq_add_neg]

def shortProp (A : RM) (t : ℝ) : RM := fun i j =>
  linearProp A.mulVecLin.toContinuousLinearMap t (Pi.single j 1) i

theorem short_prop_action (A : RM) (t : ℝ) (x : J → ℝ) :
    shortProp A t *ᵥ x=linearProp A.mulVecLin.toContinuousLinearMap t x := by
  have e : ∑ j,x j • (Pi.single j 1 : J → ℝ)=x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [←e,map_sum]
  funext i
  simp only [mulVec,dotProduct,shortProp,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem short_prop_zero (A : RM) : shortProp A 0=1 := by
  ext i j
  simp [shortProp,linear_prop_zero,Pi.single_apply,Matrix.one_apply]

theorem short_prop_deriv (A : RM) (x : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => shortProp A r *ᵥ x) (A *ᵥ (shortProp A t *ᵥ x)) t := by
  simp_rw [short_prop_action]
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' A.mulVecLin.toContinuousLinearMap t).clm_apply
      (hasDerivAt_const t x)

/-- Differentiate the once-propagated column in the source time.
This is the Duhamel integrand, with both native propagators retained. -/
theorem short_source_deriv (A : RM) (u s : ℝ) {y : ℝ → J → ℝ} {v : J → ℝ}
    (h : HasDerivAt y v s) :
    HasDerivAt (fun r => shortProp A (u-r) *ᵥ y r)
      (shortProp A (u-s) *ᵥ (v-A *ᵥ y s)) s := by
  have d : HasDerivAt (fun r : ℝ => u-r) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub u
  let D := A.mulVecLin.toContinuousLinearMap
  have b := ((hasDerivAt_exp_smul_const D (u-s)).scomp s d).clm_apply h
  simp_rw [short_prop_action]
  simpa [linearProp,Function.comp_def,ContinuousLinearMap.mul_apply,D,
    sub_eq_neg_add] using b

theorem short_prop_solution (A : RM) {y : ℝ → J → ℝ}
    (h : ∀ s,HasDerivAt y (A *ᵥ y s) s) (u : ℝ) :
    shortProp A u *ᵥ y 0=y u := by
  have z (s : ℝ) := short_source_deriv A u s (h s)
  simp only [sub_self,mulVec_zero] at z
  have e := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt) (fun s => (z s).deriv) 0 u
  simpa only [sub_zero,sub_self,short_prop_zero,one_mulVec] using e

end
end SlabHeat3D
