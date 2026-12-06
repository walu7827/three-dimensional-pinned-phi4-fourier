import SlabHeat3D.Local215Distance
import SlabHeat3D.Tower214Shift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ

private theorem step215 (b : Bool) (x : J) :
    distance215 x (move211 (transverse211 b) x)≤1 ∧
    distance215 x (move211 (-transverse211 b) x)≤1 := by
  have h : (1:ZMod M).valMinAbs.natAbs≤1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  have e : ((1:ZMod M).valMinAbs.natAbs:ℝ)≤1 := by exact_mod_cast h
  rcases x with ⟨i,y,z⟩|⟨i,y,z⟩ <;> cases b <;>
    simpa [distance215,slabDistance,slabSteps,site192,move211,packetSite,packetMomentum,
      energyIndex,transverse211,ZMod.natAbs_valMinAbs_neg] using e

theorem shift_rows215 {t : ℝ} (tp : 0<t) (b : Bool) :
    both215 distance215 (t/2) (shift211 b:G) (Real.exp t*(2*(2*(1+1/(t/2)))^3)) := by
  apply phase_rows215 tp (Real.exp_pos _).le
  intro i j
  have e : 0≤Real.exp t*Real.exp (-t*distance215 i j) := by positivity
  have u (h : distance215 i j≤1) : 1≤Real.exp t*Real.exp (-t*distance215 i j) := by
    rw [←Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  obtain ⟨x,y⟩ := step215 b i
  rw [shift211,of_apply]
  split_ifs with h k k
  · subst j; norm_num [-neg_mul]; exact u x
  · subst j; norm_num [-neg_mul]; linarith [u x]
  · subst j; norm_num [-neg_mul]; linarith [u y]
  · simpa using e

theorem chart_rows215 {t L : ℝ} (tp : 0<t) (lp : 0≤L) {U : Mat}
    (h : ∀ i j,|U i j|≤L*Real.exp (-t*slabDistance i j)) :
    both215 distance215 (t/2) (shortChart U) (max L 2*(2*(2*(1+1/(t/2)))^3)) := by
  apply phase_rows215 tp (lp.trans (le_max_left _ _))
  have z (i j : J) : 0≤max L 2*Real.exp (-t*distance215 i j) := by positivity
  rintro (i|i) (j|j) <;> simp only [short_chart_entry,chartEntry]
  · exact (h i j).trans (mul_le_mul_of_nonneg_right (le_max_left L 2) (Real.exp_pos _).le)
  · rw [abs_zero]; exact z _ _
  · rw [abs_zero]; exact z _ _
  · split
    · subst j; rw [self215,mul_zero,Real.exp_zero,mul_one,abs_one]
      exact le_trans (by norm_num : (1:ℝ)≤2) (le_max_right _ _)
    · rw [abs_zero]; exact z _ _

end
end SlabHeat3D.EulerSum
