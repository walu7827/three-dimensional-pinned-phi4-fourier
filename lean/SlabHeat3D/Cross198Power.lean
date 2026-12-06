import SlabHeat3D.Cross198Column
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J 5
local notation "Z₅" => symmetricDegrees J 5
local notation "D" => fun k : ℕ => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)
local notation "V" => slabVolume n M
local notation "H₄" => ComplexSlots J 4

theorem sum_power198 {f h : Ph → ℂ}
    (a : Integrable (fun x => ‖f x‖^2) γ) (b : Integrable (fun x => ‖h x‖^2) γ) :
    Real.sqrt (testPower ν g ε (f+h))≤
      2*(Real.sqrt (testPower ν g ε f)+Real.sqrt (testPower ν g ε h)) := by
  have vp : 0<V := slab_volume_pos
  have e : testPower ν g ε (f+h)≤2*(testPower ν g ε f+testPower ν g ε h) := by
    unfold testPower
    rw [←add_div,←mul_div_assoc,←integral_add a b,←integral_const_mul]
    apply div_le_div_of_nonneg_right _ vp.le
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) ((a.add b).const_mul 2)
    filter_upwards with x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖-‖h x‖),pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (f x) (h x)) 2]
  have nn (z : Ph → ℂ) : 0≤testPower ν g ε z :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) vp.le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,e.trans ?_⟩
  nlinarith [Real.sq_sqrt (nn f),Real.sq_sqrt (nn h),nn f,nn h,
    mul_nonneg (Real.sqrt_nonneg (testPower ν g ε f)) (Real.sqrt_nonneg (testPower ν g ε h))]

theorem eval_power198 (small : ε*D 5≤1/2) (z : Z₅) :
    Integrable (fun x => ‖lowerEvaluation U γ z.val x‖^2) γ ∧
    Real.sqrt (testPower ν g ε (lowerEvaluation U γ z.val))≤
      2*(cLength z.val/Real.sqrt V) := by
  obtain ⟨a,b⟩ := lower_evaluation_square p hg he hs small z
  refine ⟨a,?_⟩
  have vp : 0<V := slab_volume_pos
  rw [testPower,Real.sqrt_div' _ vp.le,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (coeff_nonneg _),b.trans ?_⟩
  rw [mul_pow,c_length_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (c_mass_nonneg _)

theorem eval_sub198 (z : T → ℂ) (H : H₄) :
    lowerEvaluation U γ (z-fourth198 H)=lowerEvaluation U γ z-energyAppellTensor U γ H := by
  rw [←fourth_eval198 p hg he hs]
  funext x
  simp only [lowerEvaluation,Pi.sub_apply,mul_sub,sum_sub_distrib]

end
end SlabHeat3D.EulerSum
