import SlabHeat3D.StaticScore

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "K" => hartreeMatrix ν g 0 (0 : Conf)
local notation "W" => Set.Icc (0:ℝ)

/-- Negative Euclidean gradient of the interpolated energy. This drift
belongs only to the auxiliary diffusion of R7 §2. -/
def gradientDrift (ν g ε : ℝ) (c : Conf) (h : ℝ) (x : Ph) : Ph :=
  ((fun i => -positionD i (staticEnergy ν g ε c h) x),
   fun i => -momentumD i (staticEnergy ν g ε c h) x)

def gradientDamping (ε : ℝ) (c : Conf) (h : ℝ) (q : Conf) : Conf :=
  fun i => 3*(1-h)*ε*c i+3*h*ε*(q i)^2

def gradientSecant (ε : ℝ) (c : Conf) (h : ℝ) (q r : Conf) : Conf :=
  fun i => 3*(1-h)*ε*c i+h*ε*((q i)^2+q i*r i+(r i)^2)

variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h

theorem gradient_drift_position (x : Ph) (i : I) :
    (b x).1 i= -((K *ᵥ x.1) i+3*(1-h)*ε*c i*x.1 i+h*ε*x.1 i^3) :=
  congrArg Neg.neg (static_position_score c x i)

theorem gradient_drift_momentum (x : Ph) : (b x).2= -x.2 :=
  funext fun i => congrArg Neg.neg (static_momentum_score c x i)

omit [NeZero M] in
theorem gradient_secant_diag (q : Conf) :
    gradientSecant ε c h q q=gradientDamping ε c h q := by
  funext i
  simp only [gradientSecant,gradientDamping]
  ring

include he hc hh in
omit [NeZero M] in
theorem gradient_secant_nonneg (q r : Conf) (i : I) : 0≤gradientSecant ε c h q r i := by
  have a := sub_nonneg.mpr hh.2
  have e := hh.1
  have z := hc i
  have w : 0≤(q i)^2+q i*r i+(r i)^2 := by
    nlinarith only [sq_nonneg (q i+r i),sq_nonneg (q i),sq_nonneg (r i)]
  unfold gradientSecant
  positivity

include he hc hh in
omit [NeZero M] in
theorem gradient_damping_nonneg (q : Conf) (i : I) : 0≤gradientDamping ε c h q i := by
  rw [←gradient_secant_diag]
  exact gradient_secant_nonneg he c hc hh q q i

theorem gradient_drift_difference (x y : Ph) (i : I) :
    (b x).1 i-(b y).1 i= -(K *ᵥ (x.1-y.1)) i-
      gradientSecant ε c h x.1 y.1 i*(x.1 i-y.1 i) := by
  rw [gradient_drift_position,gradient_drift_position,sub_eq_add_neg x.1,mulVec_add,
    mulVec_neg,Pi.add_apply,Pi.neg_apply,gradientSecant]
  ring

open scoped ContDiff

theorem smooth_gradient_drift : ContDiff ℝ ∞ b := by
  rw [show b=(fun x : Ph => ((fun i => -((K *ᵥ x.1) i+
    3*(1-h)*ε*c i*x.1 i+h*ε*x.1 i^3)),-x.2)) from
    funext fun x => Prod.ext (funext fun i => gradient_drift_position c x i)
      (gradient_drift_momentum c x)]
  simp only [mulVec,dotProduct]
  fun_prop

theorem gradient_drift_linearization (x v : Ph) :
    fderiv ℝ b x v =
      ((fun i => -(K *ᵥ v.1) i-gradientDamping ε c h x.1 i*v.1 i),-v.2) := by
  let L := ContinuousLinearMap.fst ℝ Conf Conf
  let R := ContinuousLinearMap.snd ℝ Conf Conf
  let P (i : I) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).comp L
  have dq (i : I) := (((((K).mulVecLin.toContinuousLinearMap.comp L |>
    (ContinuousLinearMap.proj i).comp).hasFDerivAt (x:=x)).add
    ((P i).hasFDerivAt.const_mul (3*(1-h)*ε*c i))).add
      (((P i).hasFDerivAt.pow 3).const_mul (h*ε))).neg
  have e := (hasFDerivAt_pi.mpr dq).prodMk (R.hasFDerivAt.neg)
  rw [show b=(fun y : Ph => ((fun i => -((K *ᵥ y.1) i+3*(1-h)*ε*c i*y.1 i+h*ε*y.1 i^3)),-y.2)) from funext fun y => Prod.ext (funext fun i => gradient_drift_position c y i)
    (gradient_drift_momentum c y)]
  have ee : HasFDerivAt (fun y : Ph => ((fun i => -((K *ᵥ y.1) i+3*(1-h)*ε*c i*y.1 i+h*ε*y.1 i^3)),-y.2)) _ x := e
  rw [ee.fderiv]
  apply Prod.ext
  · funext i
    simp [L,P,gradientDamping]
    ring
  · rfl

end
end SlabHeat3D
