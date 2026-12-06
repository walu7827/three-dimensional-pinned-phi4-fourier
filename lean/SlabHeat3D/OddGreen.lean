import SlabHeat3D.PositionSigns
import SlabHeat3D.PositionWard
import SlabHeat3D.BareGreen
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
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "B" => positionMoment ν g ε

theorem position_moment_swap (ν g ε : ℝ) (i j : I) (m l : ℕ) :
    positionMoment ν g ε j i l m=positionMoment ν g ε i j m l :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

include hν hg he
theorem odd_pair_positive (i j : I) (k l : ℕ) : 0≤B i j (2*k+1) (2*l+1) := by
  have h := gibbs_radial_pair hν hg he i j (fun a b => a^k*b^l)
    (fun _ _ => by positivity) (by fun_prop)
  exact h.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [pow_succ (x.1 i) (2*k),pow_succ (x.1 j) (2*l),pow_mul,pow_mul]
    ring)))

theorem cubic_pair_comparison (i j : I) : 2*B i j 3 3≤B i j 5 1+B i j 1 5 := by
  have h := gibbs_radial_pair hν hg he i j (fun a b => (a-b)^2)
    (fun _ _ => sq_nonneg _) (by fun_prop)
  have eq (x : Ph) : x.1 i*x.1 j*(x.1 i^2-x.1 j^2)^2 =
      x.1 i^5*x.1 j^1+x.1 i^1*x.1 j^5-2*(x.1 i^3*x.1 j^3) := by ring
  have t := position_monomial_integrable hν hg he i j
  simp_rw [eq] at h
  have u : Integrable (fun x : Ph => x.1 i^5*x.1 j^1+x.1 i^1*x.1 j^5) G := (t 5 1).add (t 1 5)
  rw [integral_sub u ((t 3 3).const_mul 2),
    integral_add (t 5 1) (t 1 5),integral_const_mul] at h
  exact sub_nonneg.mp h

theorem odd_green_bound (i j : I) (k : ℕ) :
    B i j (2*k+1) 1 ≤
    (((2*k+1:ℕ):ℝ)*((∏ l ∈ Finset.range k,(((2*l:ℕ):ℝ)+1))/(ν^2)^k))*K⁻¹ i j := by
  have hh := bare_green_comparison hν hg (fun a => B i a (2*k+1) 1)
    (((2*k+1:ℕ):ℝ)*(∫ x : Ph,x.1 i^(2*k) ∂G)) i (fun a => by
      have hw := position_power_ward hν hg he i a (2*k+1)
      exact (le_add_of_nonneg_right (mul_nonneg he (odd_pair_positive hν hg he i a k 1))).trans
        (le_of_eq hw)) j
  apply hh.trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (bare_green_positive hν hg i j)
  exact (le_div_iff₀' (by positivity)).2 (gibbs_site_even_moment hν hg he k i)

theorem small_odd_green (i j : I) :
    (0≤B i j 1 1 ∧ B i j 1 1≤K⁻¹ i j) ∧
    (0≤B i j 3 1 ∧ B i j 3 1≤3/ν^2*K⁻¹ i j) ∧
    (0≤B i j 5 1 ∧ B i j 5 1≤15/ν^4*K⁻¹ i j) := by
  refine ⟨⟨odd_pair_positive hν hg he i j 0 0,?_⟩,
    ⟨odd_pair_positive hν hg he i j 1 0,?_⟩,odd_pair_positive hν hg he i j 2 0,?_⟩
  · simpa using odd_green_bound hν hg he i j 0
  · have h := odd_green_bound hν hg he i j 1
    norm_num [Finset.prod_range_succ] at h
    exact h
  · have h := odd_green_bound hν hg he i j 2
    norm_num [Finset.prod_range_succ] at h
    convert h using 1
    ring


end
end SlabHeat3D
