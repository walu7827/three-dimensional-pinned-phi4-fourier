import SlabHeat3D.Down195Gram
import SlabHeat3D.LinearGradeEndpoint
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "S" => symmetricTensors J (k+1)
local notation "T" => symmetricTensors J (k+3)

variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs

def radius195 (v f : ℝ) (i : ℕ) :=
  Real.exp (diagonalExponent v f*(((i+3:ℕ):ℝ)+1)^4)

def pairCost195 (v f : ℝ) (i : ℕ) :=
  2*(returnCost v i*(1+1/v)^2*3*(((i+3:ℕ):ℝ)^2*(1+1/v)^2)+
    radius195 v f i*returnCost v i)

def sizeCost195 (v f : ℝ) (i : ℕ) :=
  2*returnCost v i*(1+1/v)^2*radius195 v f i

/-- Removing the raised observable and the actual orthogonal diagonal
projection from the Gibbs generator leaves precisely this lower grade. -/
def IsDescent195 (K : T) (Y : S) : Prop :=
  ∃ H : T, IsDiagonalOutput ν g ε
    ((physicalGradeMap p hg he U).comp (symmetricTensors J (k+3)).subtype) K H ∧
    afterDiagonal ν g ε (physicalGrade p hg he U K.val)
      (physicalGrade p hg he U (raisedTensor U⁻¹ K).val)
      (physicalGrade p hg he U H.val)=physicalGrade p hg he U Y.val

theorem board195 (hn : 0<n) (small : ε*radius195 ν g k≤1/10) (K : T) :
    ∃ Y : S, IsDescent195 p hg he hs K Y ∧
      layerSize (Y.val-(ε:ℂ) • (mult197 k • return197 U true (Equiv.refl _) K.val))≤
        ε^2*(pairCost195 ν g k*pairAtZero U⁻¹ K.val+
          ε*(sizeCost195 ν g k*layerSize K.val)) := by
  obtain ⟨O,E,Q,lo⟩ := diagonal_drift_second_line (n:=n) (M:=M) p hg he hs
    (show k+1≤k+3 by omega) le_rfl small
  obtain ⟨P,F,W,hi⟩ := diagonal_drift_second_line (n:=n) (M:=M) (k:=k+2) p hg he hs
    (le_refl (k+3)) le_rfl small
  refine ⟨trueReturn U⁻¹ ε E F K,⟨W K,?_,?_⟩,?_⟩
  · have e : (physicalGradeMap p hg he U).comp (symmetricTensors J (k+3)).subtype=P := by
      apply LinearMap.ext
      intro x
      exact physical_grade_eq p hg he (hi.grade x)
    rw [e]
    exact (hi.projection _ _).mpr rfl
  · rw [physical_grade_eq p hg he (hi.grade K),physical_grade_eq p hg he (hi.grade (W K)),
      physical_grade_eq p hg he (lo.grade _)]
    exact true_grade_return p hg he hn U⁻¹ (physical_energy_root_inverse p hg he hs).1 lo hi K
      (physical_grade_spec p hg he U _)
  rw [←leading195]
  refine (both195 p hg he hs lo hi (Real.exp_pos _).le K).trans (le_of_eq ?_)
  unfold pairCost195 sizeCost195 radius195
  ring

end
end SlabHeat3D.EulerSum
