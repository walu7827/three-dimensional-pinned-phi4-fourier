import SlabHeat3D.ShortCovariance
import SlabHeat3D.BareMultiplier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

/-- The two Fourier coordinates of a real physical column. -/
def realGrid (v : J → ℝ) (k : SlabGrid n M) (i : Bool) :=
  gridPair (fun a => (v a:ℂ)) k i

include hν in
theorem bare_grid_force (v : I → ℝ) (k : SlabGrid n M) :
    gridTransform (fun i => ((B *ᵥ v) i:ℂ)) k=
      (ω k:ℂ)^2*gridTransform (fun i => (v i:ℂ)) k := by
  have t : Bᵀ=B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (bare_periodic_positive (n:=n) (M:=M) hν).isHermitian.eq
  have e : complexStiffness B *ᵥ slabChar k=(ω k:ℂ)^2 • slabChar k := by
    rw [←Complex.ofReal_pow,bare_frequency_square hν]
    funext x
    exact bare_character ν k x
  have a : (fun i => ((B *ᵥ v) i:ℂ))=complexStiffness B *ᵥ (fun i => (v i:ℂ)) := by
    funext i
    simp [mulVec,dotProduct,complexStiffness]
  rw [a]
  change slabChar k ⬝ᵥ (complexStiffness B *ᵥ _) = _*(slabChar k ⬝ᵥ _)
  rw [dotProduct_mulVec,←mulVec_transpose,
    show (complexStiffness B)ᵀ=complexStiffness B from congrArg complexStiffness t,
    e,smul_dotProduct,smul_eq_mul]

include hν in
theorem bare_grid_initial (v : J → ℝ) (k : SlabGrid n M) :
    (ω k:ℂ)^2*realGrid (shortChart B⁻¹ *ᵥ v) k false=realGrid v k false ∧
    realGrid (shortChart B⁻¹ *ᵥ v) k true=realGrid v k true := by
  constructor
  · simp only [realGrid,gridPair,energyIndex,Bool.false_eq_true,if_false,short_chart_q]
    rw [←bare_grid_force hν,mulVec_mulVec]
    have u := (bare_periodic_positive (n:=n) (M:=M) hν).isUnit
    rw [mul_nonsing_inv _ ((B).isUnit_iff_isUnit_det.mp u),one_mulVec]
  · simp only [realGrid,gridPair,energyIndex,if_true,short_chart_p]

theorem real_grid_deriv {f : ℝ → J → ℝ} {v : J → ℝ} {u : ℝ}
    (d : HasDerivAt f v u) (k : SlabGrid n M) (i : Bool) :
    HasDerivAt (fun t => realGrid (f t) k i) (realGrid v k i) u :=
  HasDerivAt.fun_sum (u:=Finset.univ) fun a _ =>
    (hasDerivAt_pi.mp d (energyIndex i a)).ofReal_comp.const_mul (slabChar k a)

include hν in
theorem periodic_grid_deriv (v : J → ℝ) (k : SlabGrid n M) (u : ℝ) :
    let f := fun t => realGrid (shortCov B 0 t *ᵥ v) k
    HasDerivAt (fun t => f t false) (f u true) u ∧
    HasDerivAt (fun t => f t true) (-(ω k:ℂ)^2*f u false) u := by
  have d : HasDerivAt (fun t => shortCov B 0 t *ᵥ v)
      (shortDrift B 0 *ᵥ (shortCov B 0 u *ᵥ v)) u := by
    simp only [shortCov,←mulVec_mulVec]
    exact short_prop_deriv _ _ _
  constructor
  · simpa only [realGrid,gridPair,energyIndex,Bool.false_eq_true,if_false,if_true,
      short_drift_q] using real_grid_deriv d k false
  · have e := real_grid_deriv d k true
    simp only [realGrid,gridPair,energyIndex,if_true,short_drift_p,Pi.zero_apply,zero_mul,
      sub_zero,Complex.ofReal_neg] at e
    dsimp only [realGrid,gridPair,energyIndex,Bool.false_eq_true,if_false,if_true]
    rw [neg_mul,←bare_grid_force hν]
    simpa only [gridTransform,mul_neg,sum_neg_distrib] using e

end
end SlabHeat3D
