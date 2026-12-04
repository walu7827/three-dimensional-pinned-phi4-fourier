import SlabHeat3D.OrderedDecay
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped ENNReal NNReal
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup E] [Module ℝ E]

def AllPowers (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ p : ℝ≥0∞, p≠⊤ → MemLp f p μ

theorem AllPowers.integrable {f : Ω → ℝ} (h : AllPowers μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (h 1 (by simp))

theorem AllPowers.mul {f g : Ω → ℝ} (h : AllPowers μ f) (k : AllPowers μ g) :
    AllPowers μ (fun w => f w*g w) := by
  intro p hp
  have q : 2*p≠⊤ := ENNReal.mul_ne_top (by norm_num) hp
  haveI : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ←add_mul,ENNReal.inv_two_add_inv_two,one_mul]
  exact (k _ q).mul (h _ q)

/-- A centered jointly Gaussian family. The parameter space need not
have a norm and its covariance may be singular. -/
structure GaussianReadings (μ : Measure Ω) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  read : E →ₗ[ℝ] (Ω → ℝ)
  law : ∀ v, HasGaussianLaw (read v) μ
  mean : ∀ v, (∫ w, read v w ∂μ)=0

namespace GaussianReadings
variable (G : GaussianReadings μ E)

def pair (a b : E) := ∫ w, G.read a w*G.read b w ∂μ
def square (a : E) (w : Ω) := G.read a w ^ 2-G.pair a a
def tilt (f : Ω → ℝ) (v : E) := ∫ w, f w*Real.exp (G.read v w) ∂μ

theorem powers (v : E) : AllPowers μ (G.read v) := fun _ hp => (G.law v).memLp hp

theorem square_powers (a : E) : AllPowers μ (G.square a) := by
  intro p hp
  haveI := (G.law a).isProbabilityMeasure
  unfold square
  simp only [pow_two]
  exact (((G.powers a).mul (G.powers a)) p hp).sub (memLp_const _)

theorem pair_comm (a b : E) : G.pair a b=G.pair b a := by
  unfold pair
  simp_rw [mul_comm]

theorem pair_line (a b c : E) (t : ℝ) :
    G.pair a (b+t • c)=G.pair a b+t*G.pair a c := by
  have i := ((G.powers a).mul (G.powers b)).integrable
  have j := ((G.powers a).mul (G.powers c)).integrable
  unfold pair
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    mul_left_comm (G.read a _) t]
  rw [integral_add i (j.const_mul t),integral_const_mul]

theorem pair_zero (a : E) : G.pair a 0=0 := by simp [pair]

theorem tilt_one (v : E) : G.tilt (fun _ => 1) v=Real.exp (G.pair v v/2) := by
  have h := mgf_gaussianReal (G.law v).map_eq_gaussianReal 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _),variance_eq_integral (G.law v).aemeasurable,
    G.mean] at h
  simpa [tilt,pair,mgf,pow_two] using h

theorem exp_integrable (v : E) : Integrable (fun w => Real.exp (G.read v w)) μ := by
  by_contra k
  have h := G.tilt_one v
  simp only [tilt,one_mul,integral_undef k] at h
  exact (Real.exp_ne_zero _ h.symm)

theorem exp_two (v : E) : MemLp (fun w => Real.exp (G.read v w)) 2 μ := by
  apply (memLp_two_iff_integrable_sq (G.exp_integrable v).aestronglyMeasurable).mpr
  simpa only [map_add,Pi.add_apply,Real.exp_add,pow_two] using G.exp_integrable (v+v)

theorem weighted_integrable {f : Ω → ℝ} (h : AllPowers μ f) (v : E) :
    Integrable (fun w => f w*Real.exp (G.read v w)) μ :=
  (h 2 (by norm_num)).integrable_mul (G.exp_two v)

end GaussianReadings


end
end SlabHeat3D
