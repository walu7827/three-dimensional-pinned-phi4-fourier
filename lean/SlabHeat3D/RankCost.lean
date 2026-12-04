import SlabHeat3D.SiteTestMoments
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- A polynomial base raised to the rank, before summing any lattice
positions. Its coefficient depends only on the pin, local tests and
the inverse-stiffness row bound. -/
def rankBase (ν D C : ℝ) := (C+1)*(3*D*((1+1/ν^2)*9)^2)

theorem rank_cost_bound (ν : ℝ) {D C : ℝ} (hd : 0≤D) (hc : 0≤C)
    {r : ℕ} (hr : 1≤r) :
    (r:ℝ)^r*r.factorial*(r:ℝ)*((C+1)*(r:ℝ)^2)*siteMomentCost ν D r^r≤
      (rankBase ν D C*(r:ℝ)^7)^r := by
  have a : (1:ℝ)≤r := by exact_mod_cast hr
  have b : (r.factorial:ℝ)≤(r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have p : (r:ℝ)≤(r:ℝ)^r := by simpa using pow_le_pow_right₀ a hr
  have q : C+1≤(C+1)^r := by
    simpa using pow_le_pow_right₀ (show 1≤C+1 by linarith) hr
  have z : momentScale ν (4*r)≤(1+1/ν^2)*(9*r) := by
    unfold momentScale
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have e : siteMomentCost ν D r≤3*D*((1+1/ν^2)*(9*r))^2 := by
    have t := zero_le_one.trans (moment_scale_one ν (4*r))
    unfold siteMomentCost
    gcongr
  have t := site_cost_nonneg ν hd r
  calc
    _≤(r:ℝ)^r*(r:ℝ)^r*(r:ℝ)^r*((C+1)^r*((r:ℝ)^r)^2)*
        (3*D*((1+1/ν^2)*(9*r))^2)^r := by
      exact mul_le_mul (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left b (by positivity)) p (by positivity) (by positivity))
        (mul_le_mul q (pow_le_pow_left₀ (by positivity) p 2) (by positivity) (by positivity))
        (by positivity) (by positivity)) (pow_le_pow_left₀ t e r) (by positivity) (by positivity)
    _=_ := by
      rw [sq ((r:ℝ)^r)]
      simp only [←mul_pow]
      congr 1
      unfold rankBase
      ring


end
end SlabHeat3D
