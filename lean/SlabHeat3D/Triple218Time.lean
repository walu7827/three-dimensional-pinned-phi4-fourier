import SlabHeat3D.Triple218Six
import SlabHeat3D.Old218Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M l : ℕ} [NeZero M]
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "Z" => state214 U ε P Q K H g

variable {B : ℝ}
local notation "Y" => piece218 U ε P Q K H
local notation "D" => fun i => down218 U (2*(l+i)+3)
local notation "R" => fun i => newReturn218 U (2*(l+i)+3)

/-- Remainder after retaining precisely the three newest slots. -/
def tripleError218 (i : ℕ) (r : ℝ) :=
  D i (Z (i+1) r)+(6*ε) • R i (Y g i r)

theorem triple_deriv218 {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (r : ℝ) :
    HasDerivAt (tripleError218 U ε P Q K H w i) (tripleError218 U ε P Q K H (deriv w) i r) r :=
  ((D i).hasFDerivAt.comp_hasDerivAt r (state_deriv218 U ε P Q K H cw sw (i+1) r)).add
    (((R i).hasFDerivAt.comp_hasDerivAt r (piece_deriv218 U ε P Q K H cw sw i r)).const_smul (6*ε))

theorem triple_grade218 {w : ℝ → ℂ} (hb : 0≤B) (cw : ContDiff ℝ ∞ w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ) {d : ℝ} (dp : 0≤d)
    (q : ∀ r ∈ Icc (0:ℝ) B,layerSize (tripleError218 U ε P Q K H w i r)≤d ∧
      layerSize (tripleError218 U ε P Q K H (deriv w) i r)≤d) :
    gradeH1218 B (tripleError218 U ε P Q K H w i)≤timeFactor218 B (2*(l+i)+4)*d := by
  have h := triple_deriv218 U ε P Q K H cw sw i
  have e : deriv (tripleError218 U ε P Q K H w i)=tripleError218 U ε P Q K H (deriv w) i :=
    funext fun r => (h r).deriv
  have v := triple_deriv218 U ε P Q K H (contDiff_infty_iff_deriv.mp cw).2
    (tsupport_deriv_subset.trans sw) i
  refine grade_bound218 (k:=2*(l+i)+3) hb
    (continuous_iff_continuousAt.mpr fun r => (h r).continuousAt) ?_ dp ?_
  · rw [e]
    exact continuous_iff_continuousAt.mpr fun r => (v r).continuousAt
  · rw [e]
    exact q

end
end SlabHeat3D.EulerSum
