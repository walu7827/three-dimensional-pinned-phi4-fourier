import SlabHeat3D.RecordEquation
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T

def constantPhase (T : ℝ≥0) : Phase n M →L[ℝ] ThermalRecord n M T :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const _ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

def initialFlow (T : ℝ≥0) (w : BathSample M) (x : Phase n M) :=
  physicalRecord hν hg he T (x,w) 0

theorem initial_flow_input (w : BathSample M) (x : Phase n M) :
    recordInput ν g ε (initialFlow hν hg he T w x)=
      constantPhase T x+bathRecord 0 T ((0 : Phase n M),w) :=
  original_record_input hν hg he (x,w) T

theorem initial_flow_smooth (T : ℝ≥0) (w : BathSample M) :
    ContDiff ℝ ∞ (initialFlow (n:=n) hν hg he T w) := by
  apply smooth_lift_of_unique (record_input_smooth (T:=T) (n:=n) (M:=M) ν g ε) (record_input_injective ν g ε)
    (record_input_regular ν g ε)
  rw [show recordInput ν g ε ∘ initialFlow (n:=n) hν hg he T w =
    fun x => constantPhase T x+bathRecord 0 T ((0 : Phase n M),w) from
    funext (initial_flow_input hν hg he w)]
  exact (show ContDiff ℝ ∞ (constantPhase (n:=n) (M:=M) T) from
    ContinuousLinearMap.contDiff _).add contDiff_const

def firstInitial (T : ℝ≥0) (w : BathSample M) (v x : Phase n M) :=
  fderiv ℝ (initialFlow hν hg he T w) x v

def secondInitial (T : ℝ≥0) (w : BathSample M) (v x : Phase n M) :=
  fderiv ℝ (firstInitial hν hg he T w v) x v

theorem first_initial_smooth (w : BathSample M) (v : Phase n M) :
    ContDiff ℝ ∞ (firstInitial hν hg he T w v) :=
  ((initial_flow_smooth (n:=n) hν hg he T w).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem first_initial_equation (w : BathSample M) (v x : Phase n M) :
    let X := initialFlow hν hg he T w x
    let Y := firstInitial hν hg he T w v x
    Y-recordPrimitive (recordAction (driftAlong ν g ε X) Y)=constantPhase T v := by
  let F := initialFlow (n:=n) hν hg he T w
  have a := (((record_input_smooth (n:=n) (M:=M) (T:=T) ν g ε).differentiable
    (by simp)) (F x)).hasFDerivAt.comp x
      (((initial_flow_smooth (n:=n) hν hg he T w).differentiable (by simp)) x).hasFDerivAt
  rw [show recordInput ν g ε ∘ F=fun y => constantPhase T y+bathRecord 0 T ((0 : Phase n M),w)
    from funext (initial_flow_input hν hg he w)] at a
  have b := (constantPhase (n:=n) (M:=M) T).hasFDerivAt (x:=x)
  have e := DFunLike.congr_fun (a.unique (b.add_const _)) v
  rw [ContinuousLinearMap.comp_apply,record_input_derivative] at e
  exact e


end
end SlabHeat3D
