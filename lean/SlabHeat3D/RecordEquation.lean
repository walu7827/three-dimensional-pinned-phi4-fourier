import SlabHeat3D.RecordPolynomial
import SlabHeat3D.RecordInverse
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

variable (ν g ε : ℝ)

def recordInput (X : R) := X-recordPrimitive (driftCurve ν g ε X)

def driftAlong (X : R) : C(H,Phase n M →L[ℝ] Phase n M) :=
  ⟨_,((smooth_slabDrift ν g ε).fderiv_right (m:=∞) (by simp)).continuous.comp X.continuous⟩

theorem record_input_smooth : ContDiff ℝ ∞ (recordInput (n:=n) (M:=M) (T:=T) ν g ε) := by
  have p : ContDiff ℝ ∞ (recordPrimitive : R →L[ℝ] R) := ContinuousLinearMap.contDiff _
  exact contDiff_id.sub (p.comp (drift_curve_smooth ν g ε))

theorem record_input_derivative (X Y : R) :
    fderiv ℝ (recordInput ν g ε) X Y=Y-recordPrimitive (recordAction (driftAlong ν g ε X) Y) := by
  have p : HasFDerivAt (recordPrimitive : R →L[ℝ] R) recordPrimitive (driftCurve ν g ε X) :=
    ContinuousLinearMap.hasFDerivAt _
  have d := ((drift_curve_smooth (T:=T) (n:=n) (M:=M) ν g ε).differentiable (by simp) X).hasFDerivAt
  have b : fderiv ℝ (driftCurve ν g ε) X Y=recordAction (driftAlong ν g ε X) Y :=
    ContinuousMap.ext (drift_curve_derivative ν g ε X Y)
  change fderiv ℝ (id - ((recordPrimitive : R →L[ℝ] R) ∘ driftCurve ν g ε)) X Y=_
  rw [((hasFDerivAt_id X).sub (p.comp X d)).fderiv]
  exact congrArg (fun Z => Y-recordPrimitive Z) b

theorem record_input_regular (X : R) : Function.Bijective (fderiv ℝ (recordInput ν g ε) X) := by
  change Function.Bijective (fun Y => fderiv ℝ (recordInput ν g ε) X Y)
  simp_rw [record_input_derivative]
  exact record_linear_bijective _

theorem record_input_solution (X W : R) (h : recordInput ν g ε X=W) :
    IsRecord (slabDrift ν g ε) (extendRecord W) (extendRecord W 0) T (extendRecord X) := by
  refine ⟨(extend_record_cont X).continuousOn,?_⟩
  intro t ht
  let u : H := ⟨t,ht⟩
  have e := record_integral_eq (driftCurve ν g ε X)
    (fun r => slabDrift ν g ε (extendRecord X r))
    (fun s => by dsimp only; rw [extend_record_at]; rfl) u
  have a : X u-recordPrimitive (driftCurve ν g ε X) u=W u := DFunLike.congr_fun h u
  change extendRecord X u=extendRecord W 0+(∫ r in (0:ℝ)..(u:ℝ), slabDrift ν g ε (extendRecord X r))+
    (extendRecord W u-extendRecord W 0)
  rw [extend_record_at,extend_record_at,←e,←a]
  abel

theorem record_input_injective :
    Function.Injective (recordInput (T:=T) (n:=n) (M:=M) ν g ε) := by
  intro X Y h
  have e := (record_input_solution ν g ε X _ h).eqOn
    ((smooth_slabDrift ν g ε).of_le (by simp)) (extend_record_cont _)
    (record_input_solution ν g ε Y _ rfl)
  exact ContinuousMap.ext (fun t => (extend_record_at X t).symm.trans
    ((e t.property).trans (extend_record_at Y t)))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

theorem original_record_input (z : PreparedSample n M) (T : ℝ≥0) :
    recordInput ν g ε (physicalRecord hν hg he T z 0)=
      ContinuousMap.const _ z.1+bathRecord 0 T z := by
  apply ContinuousMap.ext
  intro t
  let X := physicalRecord hν hg he T z 0
  have e := record_integral_eq (driftCurve ν g ε X)
    (fun s => slabDrift ν g ε (microPath ν g ε 0 z s)) (fun _ => rfl) t
  have a := (preparedState_record hν hg he 0 T z).2 t t.property
  change microPath ν g ε 0 z t-recordPrimitive (driftCurve ν g ε X) t=
    z.1+(actualDrive 0 z t-actualDrive 0 z 0)
  change microPath ν g ε 0 z t=z.1+(∫ s in (0:ℝ)..(t:ℝ), slabDrift ν g ε (microPath ν g ε 0 z s))+_ at a
  rw [e,a]
  abel


end
end SlabHeat3D
