import SlabHeat3D.RecordPrimitive
import SlabHeat3D.WeakSource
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

def siteQ (i : I) : Phase n M →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def siteP (i : I) : Phase n M →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

def sitePush (i : I) := ContinuousLinearMap.toSpanSingleton ℝ (momentumDirection i)

theorem site_push_sum (w : Field n M) :
    (∑ i, sitePush i (w i))=((0,w) : Phase n M) := by
  apply Prod.ext
  · simp [sitePush,momentumDirection,Prod.fst_sum]
  · funext j
    simp [sitePush,momentumDirection,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]

variable (ν g ε : ℝ)

def driftCurve (X : R) : R := ⟨_,(smooth_slabDrift ν g ε).continuous.comp X.continuous⟩

theorem drift_curve_polynomial (X : R) :
    driftCurve ν g ε X=recordMap (harmonicSlabDrift ν g) X -
      ∑ i, recordMap (sitePush i) (ε • (recordMap (siteQ i) X)^3) := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.sub_apply,ContinuousMap.sum_apply]
  change slabDrift ν g ε (X t)=harmonicSlabDrift ν g (X t) -
    ∑ i, sitePush i ((ε • (recordMap (siteQ i) X)^3) t)
  rw [physical_drift_split]
  simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
  exact congrArg (harmonicSlabDrift ν g (X t)-·)
    (site_push_sum (fun i => ε*((X t).1 i)^3)).symm

theorem drift_curve_smooth : ContDiff ℝ ∞ (driftCurve (n:=n) (M:=M) (T:=T) ν g ε) := by
  rw [funext (drift_curve_polynomial ν g ε)]
  apply ContDiff.sub
  · exact ContinuousLinearMap.contDiff _
  apply ContDiff.sum
  intro i _
  let L : C(H,ℝ) →L[ℝ] R := recordMap (sitePush i)
  let Q : R →L[ℝ] C(H,ℝ) := recordMap (siteQ i)
  have hl : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  have hq : ContDiff ℝ ∞ Q := ContinuousLinearMap.contDiff _
  exact hl.comp ((show ContDiff ℝ ∞ (fun _ : R => ε) from contDiff_const).smul (hq.pow 3))

theorem drift_curve_derivative (X Y : R) (t : H) :
    fderiv ℝ (driftCurve ν g ε) X Y t=fderiv ℝ (slabDrift ν g ε) (X t) (Y t) := by
  let L : R →L[ℝ] Phase n M := ContinuousMap.evalCLM ℝ t
  have a := L.hasFDerivAt.comp X
    (((drift_curve_smooth (T:=T) (n:=n) (M:=M) ν g ε).differentiable (by simp)) X).hasFDerivAt
  have b := (((smooth_slabDrift (n:=n) (M:=M) ν g ε).differentiable (by simp)) (L X)).hasFDerivAt.comp X L.hasFDerivAt
  exact DFunLike.congr_fun (a.unique b) Y


end
end SlabHeat3D
