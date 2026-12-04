import SlabHeat3D.SlotObservable
import SlabHeat3D.FrameAscent
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he

theorem real_trial_combination {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {a : ι → Ph → ℝ} (h : ∀ i, Function.HasTemperateGrowth (a i))
    {f : Ph → ℝ} (hf : Function.HasTemperateGrowth f) (e : ∀ x, f x=∑ i ∈ s, c i*a i x) :
    v hf=∑ i ∈ s, c i • v (h i) := by
  classical
  have p : ((∑ i ∈ s, c i • v (h i) : H) : Ph → ℝ)=ᵐ[G] (fun x => ∑ i ∈ s, c i*a i x) := by
    clear e
    induction s using Finset.induction_on with
    | empty => simpa using Lp.coeFn_zero ℝ 2 G
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      filter_upwards [Lp.coeFn_add (c i • v (h i)) (∑ j ∈ s, c j • v (h j)),
        Lp.coeFn_smul (c i) (v (h i)),(physical_trial_L2 hν hg he (h i)).coeFn_toLp,ih]
        with x u w t q
      rw [u,Pi.add_apply,w,Pi.smul_apply,smul_eq_mul,q]
      unfold realTrial
      rw [t]
  apply Lp.ext
  filter_upwards [(physical_trial_L2 hν hg he hf).coeFn_toLp,p] with x u w
  rw [w,←e]
  exact u

variable {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he

def framePolynomial (b : Frame k) (x : Q (2*k+2)) (y : Ph) :=
  ∑ i, b.basis.repr x i*b.a i y

theorem frame_polynomial_degree (b : Frame k) (x : Q (2*k+2)) :
    Pol (2*k+4) (framePolynomial hν hg he b x) :=
  ParityPolynomial.finset_sum univ (fun i _ => (b.degree i).scale (b.basis.repr x i))

theorem frame_polynomial_value (b : Frame k) (x : Q (2*k+2)) :
    v (frame_polynomial_degree hν hg he b x).temperate=x.val := by
  have e := congrArg (fun y : Q (2*k+2) => y.val) (b.basis.sum_repr x)
  dsimp only at e
  rw [Submodule.coe_sum] at e
  rw [real_trial_combination hν hg he univ (fun i => b.basis.repr x i)
    (fun i => (b.degree i).temperate) _ (fun _ => rfl)]
  simp only [Submodule.coe_smul] at e
  simp_rw [b.realizes]
  exact e

theorem frame_polynomial_generator (b : Frame k) (x : Q (2*k+2)) :
    v (physical_trial_generator_temperate ν g ε 0 (frame_polynomial_degree hν hg he b x).temperate)=
      ∑ i, b.basis.repr x i • v (physical_trial_generator_temperate ν g ε 0 (b.degree i).temperate) :=
  real_trial_combination hν hg he univ (fun i => b.basis.repr x i)
    (fun i => physical_trial_generator_temperate ν g ε 0 (b.degree i).temperate) _
    (trial_sum_generator ν g ε 0 univ _ (fun i => (b.degree i).temperate))

end
end SlabHeat3D
