import SlabHeat3D.SiteTests
import SlabHeat3D.HartreeVariations
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

/-- A fixed monomial basis (all pairs of total degree at most four)
gives a uniform cost whenever its coefficients are uniformly bounded. -/
theorem local_polynomial_test {β : Type*} (s : Finset β) (i : I)
    (a b : β → ℕ) (u : β → ℝ) (hd : ∀ t ∈ s,a t+b t≤4)
    {L : ℝ} (hu : ∀ t ∈ s,|u t|≤L) :
    SiteTest i (s.card*(4*L)) (fun x => ∑ t ∈ s,u t*(x.1 i^a t*x.2 i^b t)) := by
  apply (site_test_sum s (fun t ht => site_monomial_test i _ _ (hd t ht) (u t))).enlarge
  simpa using Finset.sum_le_sum (s:=s)
    (fun t ht => mul_le_mul_of_nonneg_left (hu t ht) (show (0:ℝ)≤4 by norm_num))

theorem site_position_test (i : I) : SiteTest i 4 (fun x => x.1 i) := by
  simpa using site_monomial_test i 1 0 (by decide) 1

theorem site_momentum_test (i : I) : SiteTest i 4 (fun x => x.2 i) := by
  simpa using site_monomial_test i 0 1 (by decide) 1

theorem SiteTest.add {i : I} {A B : ℝ} {f g : Ph → ℝ}
    (a : SiteTest i A f) (b : SiteTest i B g) :
    SiteTest i (A+B) (fun x => f x+g x) := by
  refine ⟨a.growth.add b.growth,fun x => ?_,fun x v => ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a.value x) (b.value x))
  · rw [fderiv_fun_add (a.growth.1.differentiable (by simp) x)
      (b.growth.1.differentiable (by simp) x),ContinuousLinearMap.add_apply,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a.direction x v) (b.direction x v))

theorem site_insertion_test (c : Field n M) (i : I) :
    SiteTest i (1+6*|c i|) (quarticInsertion c i) := by
  have a := (site_monomial_test i 4 0 (by decide) (1/4)).add
    (site_monomial_test i 2 0 (by decide) (-3*c i/2))
  have e : quarticInsertion c i=(fun x : Ph =>
      1/4*(x.1 i^4*x.2 i^0)+(-3*c i/2)*(x.1 i^2*x.2 i^0)) := by
    funext x
    unfold quarticInsertion
    ring
  rw [e]
  apply a.enlarge
  rw [abs_div,abs_div,abs_mul,abs_neg]
  norm_num
  linarith

theorem hartree_insertion_test {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (he : 0≤ε) (hs : 3*ε<ν^4) (i : I) :
    SiteTest i (1+6*(1/ν^2)) (quarticInsertion (hartreeProfile n M hν hg he hs) i) := by
  obtain ⟨a,b⟩ := (physical_hartree_self_consistent (n:=n) (M:=M) hν hg he hs).1 i
  apply (site_insertion_test _ _).enlarge
  rw [abs_of_pos a]
  gcongr


end
end SlabHeat3D
