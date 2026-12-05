import SlabHeat3D.SignedRead
import SlabHeat3D.RestrictedFaceBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs
theorem face_action_freeze (x : E → ℂ) (v : Bool) {S : Set ℝ} {B : ℝ}
    (ha : S ⊆ Set.Icc 0 B) {φ : ℝ → ℂ} (hφ : Continuous φ) (z : ℂ) :
    faceAction U x v φ S-z • faceAction U x v (fun _ => 1) S=
      faceAction U x v (fun t => φ t-z) S := by
  funext i
  have a : IntegrableOn (fun t => faceIntegrand U x v φ t i) S volume :=
    (face_integrand_cont U x v hφ i).integrableOn_Icc.mono_set ha
  have b : IntegrableOn (fun t => faceIntegrand U x v (fun _ => 1) t i) S volume :=
    (face_integrand_cont U x v continuous_const i).integrableOn_Icc.mono_set ha
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,faceAction,faceAction,←integral_const_mul,
    ←integral_sub a (b.const_mul z),faceAction]
  simp only [faceIntegrand,one_mul,sub_mul]

/-- Phase replacement in R6 (50), using the two factors of (44). -/
theorem both_read_freeze (x : E → ℂ) {S : Set ℝ} {B L : ℝ}
    (hB : 0≤B) (ms : MeasurableSet S) (ha : S ⊆ Set.Icc 0 B)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (z : ℂ) (hL : 0≤L) (hp : ∀ t ∈ S,‖φ t-z‖≤L) :
    cLength (bothRead A x φ S-z • bothRead A x (fun _ => 1) S)≤L*cLength x := by
  have a (v : Bool) :
      cLength (faceAction A x v φ S-z • faceAction A x v (fun _ => 1) S)≤L*cLength x/2 := by
    rw [face_action_freeze _ _ _ ha hφ]
    refine (face_action_bound hν he hs x v hB ms ha (hφ.sub continuous_const) hL hp).trans ?_
    refine (mul_le_mul_of_nonneg_left (restricted_face_energy hν he hs x v hB ha)
      (mul_nonneg hL (Real.sqrt_nonneg _))).trans_eq ?_
    nlinarith only [congrArg (fun r => L*cLength x*r)
      (Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2))]
  rw [bothRead,bothRead,smul_add,add_sub_add_comm]
  exact (coeff_add _ _).trans ((add_le_add (a false) (a true)).trans_eq (by ring))

end
end SlabHeat3D
