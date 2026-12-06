import SlabHeat3D.Cross198Cost
import SlabHeat3D.Cross198Power
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "X" => ComplexSlots J 6
local notation "Z₅" => symmetricDegrees J 5
local notation "D" => fun k : ℕ => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)
local notation "O" => physicalGrade p hg he U
local notation "H₄" => ComplexSlots J 4
local notation "r₄" => fun K : X => (-120*(ε:ℂ)) • return197 U false (Equiv.refl _) K
local notation "a₆" => (D 6+2*D 5*D 6)*Real.sqrt (Nat.factorial 6:ℝ)
local notation "b₆" => 2*D 6*Real.sqrt (Nat.factorial 6:ℝ)
local notation "a₄" => Real.sqrt (Nat.factorial 4:ℝ)
local notation "b₄" => Real.exp (gradeExponent ν g*(((4:ℕ):ℝ)+1)^2)

/-- R22 (198) before taking the board limit. The two errors are the
quadratic cost of the true lower projection and the coefficient error
in replacing its position return by the proposed four-tensor. -/
theorem estimate198 (small : ε*D 5≤1/2) (le : ε≤1)
    (grade : ε*Real.exp ((max 0 (degreeExponent ν g))*(((4:ℕ):ℝ)+1)^4)≤1/10)
    (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a)
    (H : H₄) (hh : ∀ σ a,H (slotPerm σ a)=H a) :
    let q := ε^2*layerSize K
    let r := a₆*q+a₄*layerSize (r₄ K-H)
    Real.sqrt (testPower ν g ε (energyAppellTensor U γ K-O K-O H))≤
      2*(2*r+b₄*(b₆*q+r)) := by
  intro q r
  obtain ⟨z,eq,err,cost⟩ := cost198 p hg he hs small le K hk H
  let y : Z₅ := ⟨fourth198 H,fourth_sym198 H hh⟩
  obtain ⟨i,h⟩ := eval_power198 p hg he hs small (z-y)
  change Integrable (fun x => ‖lowerEvaluation U γ (z.val-fourth198 H) x‖^2) γ at i
  change Real.sqrt (testPower ν g ε (lowerEvaluation U γ (z.val-fourth198 H)))≤_ at h
  rw [eval_sub198] at i h
  have a := physical_grade_spec p hg he U (k:=3) H
  have b := (gibbs_grade_power p hg he hs (le_refl 4) le_rfl grade H hh a).1
  have t := gibbs_grade_star_bound p hg he hs (le_refl 4) le_rfl grade H hh a
  rw [Real.sqrt_div' _ slab_volume_pos.le] at t
  rw [eq,←sub_add_sub_cancel (lowerEvaluation U γ z.val) (energyAppellTensor U γ H) (O H)]
  refine (sum_power198 i b).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.trans (mul_le_mul_of_nonneg_left err (by norm_num))) ?_) (by norm_num))
  refine t.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cost (Real.exp_pos _).le))
  change ε*b₄*layerSize H=b₄*(ε*layerSize H)
  ring

end
end SlabHeat3D.EulerSum
