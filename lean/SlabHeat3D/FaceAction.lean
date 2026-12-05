import SlabHeat3D.FaceSignal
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

/-- Contribution of one face on a time set to the vector in R6 (50).
The kernel is real. Its input index i becomes the output of the adjoint. -/
def faceIntegrand (x : E → ℂ) (v : Bool) (φ : ℝ → ℂ) (t : ℝ) (i : E) :=
  φ t*∑ p,(coefficientEntry U t i (faceIndex (v,p)):ℂ)*faceSignal U x v t p

def faceAction (x : E → ℂ) (v : Bool) (φ : ℝ → ℂ) (A : Set ℝ) (i : E) :=
  ∫ t in A,faceIntegrand U x v φ t i

theorem face_integrand_cont (x : E → ℂ) (v : Bool) {φ : ℝ → ℂ} (hφ : Continuous φ) (i : E) :
    Continuous (fun t => faceIntegrand U x v φ t i) :=
  hφ.mul (continuous_finset_sum _ fun p _ =>
    (Complex.continuous_ofReal.comp (coefficient_cont U i (faceIndex (v,p)))).mul
      (face_signal_cont U x v p))

theorem face_integrand_pair (x y : E → ℂ) (v : Bool) (φ : ℝ → ℂ) (t : ℝ) :
    (∑ i,conj (y i)*faceIntegrand U x v φ t i)=
      φ t*∑ p,conj (faceSignal U y v t p)*faceSignal U x v t p := by
  unfold faceIntegrand
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show faceSignal U y v t p=∑ a,y a*(coefficientEntry U t a (faceIndex (v,p)):ℂ) from rfl,map_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,Complex.conj_ofReal]
  ring

theorem face_action_pair (x y : E → ℂ) (v : Bool) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {A : Set ℝ} {B : ℝ} (ha : A ⊆ Set.Icc 0 B) :
    (∑ i,conj (y i)*faceAction U x v φ A i)=
      ∫ t in A,φ t*∑ p,conj (faceSignal U y v t p)*faceSignal U x v t p := by
  simp_rw [←face_integrand_pair]
  rw [integral_finset_sum _ (fun i _ =>
    ((face_integrand_cont U x v hφ i).integrableOn_Icc.mono_set ha).integrable.const_mul (conj (y i)))]
  simp only [faceAction,integral_const_mul]

end
end SlabHeat3D
