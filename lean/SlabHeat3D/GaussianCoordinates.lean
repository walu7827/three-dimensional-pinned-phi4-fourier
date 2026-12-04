import SlabHeat3D.FourSquares
import Mathlib.Probability.Distributions.Gaussian.Multivariate
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateFamily (K : Matrix ι ι ℝ) :
    GaussianReadings (multivariateGaussian 0 K) (StrongDual ℝ (EuclideanSpace ℝ ι)) where
  read := { toFun := fun L => fun x => L x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
  law := fun L => IsGaussian.hasGaussianLaw_id.map L
  mean := fun L => by
    change (∫ x, L x ∂multivariateGaussian 0 K)=0
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian,map_zero]

theorem coordinate_pair {K : Matrix ι ι ℝ} (h : K.PosSemidef) (a b : ι) :
    (coordinateFamily K).pair (EuclideanSpace.proj a) (EuclideanSpace.proj b)=K a b := by
  have m (i : ι) : (∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian 0 K)=0 :=
    (coordinateFamily K).mean (EuclideanSpace.proj i)
  have e := covariance_eval_multivariateGaussian (μ := 0) h a b
  rw [covariance,m,m] at e
  simp only [sub_zero] at e
  exact e

def centeredFour {α : Type*} (v : α → ℝ) (a b c d : α) (x : α → ℝ) :=
  (x a^2-v a)*(x b^2-v b)*(x c^2-v c)*(x d^2-v d)

def fourCovariances {α : Type*} (K : α → α → ℝ) (a b c d : α) :=
  GaussianReadings.squareMoment (K a b) (K a c) (K b c) (K a d) (K b d) (K c d)

theorem coordinate_four {K : Matrix ι ι ℝ} (h : K.PosSemidef) (a b c d : ι) :
    let f := fun x : EuclideanSpace ℝ ι => centeredFour (fun i => K i i) a b c d (fun i => x i)
    Integrable f (multivariateGaussian 0 K) ∧
      (∫ x, f x ∂multivariateGaussian 0 K)=fourCovariances K a b c d := by
  let G := coordinateFamily K
  let P := fun i : ι => EuclideanSpace.proj (𝕜 := ℝ) i
  have j := G.four_integrable (P a) (P b) (P c) (P d)
  have e := G.four_squares (P a) (P b) (P c) (P d)
  simp only [G,P,GaussianReadings.square,coordinate_pair h] at j e
  exact ⟨j,e⟩


end
end SlabHeat3D
