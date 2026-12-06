import SlabHeat3D.InitialFlow
import SlabHeat3D.DriftVariation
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "X₀" => initialFlow hν hg he T
local notation "Y₀" => firstInitial hν hg he T
local notation "Z₀" => secondInitial hν hg he T

theorem second_initial_equation (w : BathSample M) (v x : Phase n M) :
    let X := X₀ w x
    let Y := Y₀ w v x
    let Z := Z₀ w v x
    Z-recordPrimitive (recordAction (driftAlong ν g ε X) Z)=
      -recordPrimitive (curvatureLoad ε X Y) := by
  let F := fun a => recordAction (driftAlong ν g ε (X₀ w a)) (Y₀ w v a)
  have c := initial_flow_smooth (n:=n) hν hg he T w
  have d := first_initial_smooth (T:=T) hν hg he w v
  have f : ContDiff ℝ ∞ F := action_smooth ν g ε c d
  have L : HasFDerivAt (recordPrimitive : R →L[ℝ] R) recordPrimitive (F x) :=
    ContinuousLinearMap.hasFDerivAt _
  have a := (((d.differentiable (by simp)) x).hasFDerivAt).sub
    (L.comp x ((f.differentiable (by simp)) x).hasFDerivAt)
  have eq : Y₀ w v - ((recordPrimitive : R →L[ℝ] R) ∘ F)=fun _ => constantPhase T v :=
    funext (first_initial_equation hν hg he w v)
  rw [eq] at a
  have e := DFunLike.congr_fun (a.unique (hasFDerivAt_const (constantPhase T v) x)) v
  change Z₀ w v x-recordPrimitive (fderiv ℝ F x v)=0 at e
  have k : fderiv ℝ F x v=recordAction (driftAlong ν g ε (X₀ w x)) (Z₀ w v x)-
      curvatureLoad ε (X₀ w x) (Y₀ w v x) := action_derivative ν g ε c d x v rfl
  rw [k,map_sub,sub_sub_eq_add_sub] at e
  dsimp only
  exact eq_neg_of_add_eq_zero_left (by rw [←e]; abel)

theorem initial_variations (w : BathSample M) (v x : Phase n M) (t : H) :
    let Y := Y₀ w v x
    let Z := Z₀ w v x
    let A := fun r => fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 (x,w) r)
    Y t=v+(∫ r in (0:ℝ)..(t:ℝ), A r (extendRecord Y r)) ∧
    Z t=(∫ r in (0:ℝ)..(t:ℝ), A r (extendRecord Z r) -
      (0,fun i => 6*ε*(microPath ν g ε 0 (x,w) r).1 i*
        (extendRecord Y r).1 i*(extendRecord Y r).1 i)) := by
  intro Y Z A
  let X := X₀ w x
  have a : Y-recordPrimitive (recordAction (driftAlong ν g ε X) Y)=constantPhase T v :=
    first_initial_equation hν hg he w v x
  have b : Z=recordPrimitive (recordAction (driftAlong ν g ε X) Z-curvatureLoad ε X Y) := by
    rw [map_sub]
    have h : Z-recordPrimitive (recordAction (driftAlong ν g ε X) Z)=
        -recordPrimitive (curvatureLoad ε X Y) := second_initial_equation hν hg he w v x
    rw [sub_eq_iff_eq_add] at h
    exact h.trans (by abel)
  constructor
  · rw [sub_eq_iff_eq_add] at a
    refine (DFunLike.congr_fun a t).trans (congrArg (v+·) (record_integral_eq _ _ ?_ t))
    intro s
    dsimp only
    rw [extend_record_at]
    rfl
  refine (DFunLike.congr_fun b t).trans (record_integral_eq _ _ ?_ t)
  intro s
  dsimp only
  rw [extend_record_at,extend_record_at]
  rfl


end
end SlabHeat3D
