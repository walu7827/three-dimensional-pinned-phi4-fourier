import SlabHeat3D.MacroLayerEstimate
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

theorem port_phase_deriv (ξ t : ℝ) :
    HasDerivAt (portPhase ξ) (portPhase ξ t*((ξ:ℂ)*Complex.I)) t := by
  simpa only [portPhase,mul_one] using
    ((((hasDerivAt_id' t).const_mul ξ).ofReal_comp).mul_const Complex.I).cexp

theorem triangle_phase_deriv (R ξ t : ℝ) :
    HasDerivAt (trianglePhase R ξ)
      (((ξ:ℂ)*Complex.I)*trianglePhase R ξ t-(R:ℂ)⁻¹*portPhase ξ t) t := by
  apply ((((hasDerivAt_const t (1:ℝ)).sub
    ((hasDerivAt_id' t).div_const R)).ofReal_comp).mul (port_phase_deriv ξ t)).congr_deriv
  unfold trianglePhase
  simp only [Pi.sub_apply]
  push_cast
  ring

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "X" => ComplexSlots J (k+1)

/-- The unweighted average with the same phase as the triangular integral. -/
def layerMean (B : Mat) (R ξ : ℝ) (x : X) :=
  (R:ℂ)⁻¹ • layerIntegral B R (portPhase ξ) x

theorem harmonic_complex_scale (B : Mat) (a : ℂ) (x : X) :
    harmonicOperator B k (a • x)=a • harmonicOperator B k x := by
  change harmonicAction B (a • x)=a • harmonicAction B x
  funext v
  simp only [harmonicAction,driftLeg,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- R20 (178), before taking the Gibbs projection. The derivative of
the linear taper contributes the average and the lower endpoint gives -x. -/
theorem triangle_generator (B : Mat) {R : ℝ} (hr : 0<R) (ξ : ℝ) (x : X) :
    let y := layerIntegral B R (trianglePhase R ξ) x
    harmonicAction B y+((ξ:ℂ)*Complex.I) • y=layerMean B R ξ x-x := by
  let A := harmonicOperator B k
  let z := fun t => propagateSlots B t x
  let f := fun t => trianglePhase R ξ t • z t
  let b := fun t => portPhase ξ t • z t
  let s := (ξ:ℂ)*Complex.I
  let d := fun t => A (f t)+s • f t-(R:ℂ)⁻¹ • b t
  have dz (t) : HasDerivAt z (A (z t)) t := propagate_deriv B x t
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have cf : Continuous f := (continuous_iff_continuousAt.mpr
    (fun t => (triangle_phase_deriv R ξ t).continuousAt)).smul cz
  have cb : Continuous b := (continuous_iff_continuousAt.mpr
    (fun t => (port_phase_deriv ξ t).continuousAt)).smul cz
  have ca : Continuous (fun t => A (f t)) := A.continuous.comp cf
  have cs : Continuous (fun t => s • f t) := continuous_const.smul cf
  have cr : Continuous (fun t => (R:ℂ)⁻¹ • b t) := continuous_const.smul cb
  have df (t) : HasDerivAt f (d t) t := by
    apply ((triangle_phase_deriv R ξ t).smul (dz t)).congr_deriv
    dsimp only [d,f,b,A,s]
    rw [harmonic_complex_scale,sub_smul,mul_smul,mul_smul (R:ℂ)⁻¹]
    abel
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=R)
    (fun t _ => df t) (((ca.add cs).sub cr).intervalIntegrable ..)
  have ef : f R=0 := by simp [f,trianglePhase,show (R:ℂ)≠0 by exact_mod_cast hr.ne']
  have ez : f 0=x := by simp [f,trianglePhase,portPhase,z,propagate_zero]
  rw [ef,ez,intervalIntegral.integral_of_le hr.le,←integral_Icc_eq_integral_Ioc] at e
  have ii {u : ℝ → X} (c : Continuous u) : Integrable u (volume.restrict (Icc 0 R)) :=
    c.continuousOn.integrableOn_compact isCompact_Icc
  change (∫ t in Icc (0:ℝ) R,A (f t)+s • f t-(R:ℂ)⁻¹ • b t)=0-x at e
  have cas : Continuous (fun t => A (f t)+s • f t) := ca.add cs
  rw [integral_sub (ii cas) (ii cr),integral_add (ii ca) (ii cs),
    A.integral_comp_comm (ii cf),integral_smul,integral_smul] at e
  change A (∫ t in Icc (0:ℝ) R,f t)+s • (∫ t in Icc (0:ℝ) R,f t)=
    (R:ℂ)⁻¹ • (∫ t in Icc (0:ℝ) R,b t)-x
  exact sub_eq_iff_eq_add.mp e |>.trans (by abel)

end
end SlabHeat3D
