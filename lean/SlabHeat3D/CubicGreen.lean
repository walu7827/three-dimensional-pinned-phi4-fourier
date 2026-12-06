import SlabHeat3D.OddGreen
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

def centeredCubic (c : Conf) (i : I) (x : Ph) := x.1 i^3-3*c i*x.1 i

theorem centered_cubic_growth (c : Conf) (i : I) :
    Function.HasTemperateGrowth (centeredCubic c i) := by
  unfold centeredCubic
  have h := phase_position_temperate i
  exact (h.pow 3).sub ((Function.HasTemperateGrowth.const (3*c i)).mul h)

include hν hg he in
theorem centered_cubic_pair (c : Conf) (i j : I) :
    (∫ x,centeredCubic c i x*centeredCubic c j x ∂G) =
    (B i j 3 3+9*c i*c j*B i j 1 1)-(3*c j*B i j 3 1+3*c i*B j i 3 1) := by
  have e (x : Ph) : centeredCubic c i x*centeredCubic c j x =
      (x.1 i^3*x.1 j^3+9*c i*c j*(x.1 i^1*x.1 j^1))-
      (3*c j*(x.1 i^3*x.1 j^1)+3*c i*(x.1 j^3*x.1 i^1)) := by
    unfold centeredCubic
    ring
  have t := position_monomial_integrable (n:=n) (M:=M) hν hg he
  have a := (t i j 1 1).const_mul (9*c i*c j)
  have b := (t i j 3 1).const_mul (3*c j)
  have d := (t j i 3 1).const_mul (3*c i)
  simp_rw [e]
  rw [integral_sub,integral_add (t i j 3 3) a,integral_add b d,
    integral_const_mul,integral_const_mul,integral_const_mul]
  · rfl
  · exact (t i j 3 3).add a
  · exact b.add d

private theorem cubic_envelope {a b u v r s t p : ℝ}
    (ha : 0≤a ∧ a≤p) (hb : 0≤b ∧ b≤p) (hu : 0≤u)
    (hv : 0≤v ∧ v≤u) (hr : 0≤r ∧ r≤3*p*u) (hs : 0≤s ∧ s≤3*p*u)
    (ht : 0≤t ∧ t≤15*p^2*u) :
    |(t+9*a*b*v)-(3*b*r+3*a*s)|≤24*p^2*u := by
  have hp := ha.1.trans ha.2
  have x := mul_le_mul (mul_le_mul ha.2 hb.2 hb.1 hp) hv.2 hv.1 (mul_nonneg hp hp)
  have y := mul_le_mul hb.2 hr.2 hr.1 hp
  have z := mul_le_mul ha.2 hs.2 hs.1 hp
  apply abs_le.mpr
  constructor
  · linarith only [y,z,ht.1,mul_nonneg (mul_nonneg ha.1 hb.1) hv.1,mul_nonneg (sq_nonneg p) hu]
  · linarith only [x,ht.2,mul_nonneg hb.1 hr.1,mul_nonneg ha.1 hs.1]

include hν hg he in
/-- Keep the two signs separate. Their coefficients are bounded by 24
and 18 respectively, so the absolute bound needs only 24. -/
theorem centered_cubic_green (c : Conf) (hc : ∀ i,0≤c i ∧ c i≤1/ν^2) (i j : I) :
    |∫ x,centeredCubic c i x*centeredCubic c j x ∂G|≤24/ν^4*K⁻¹ i j := by
  obtain ⟨u,r,p⟩ := small_odd_green hν hg he i j
  obtain ⟨_,s,q⟩ := small_odd_green hν hg he j i
  rw [bare_green_swap hν hg i j] at s q
  have t := cubic_pair_comparison hν hg he i j
  rw [←position_moment_swap ν g ε i j 1 5] at t
  rw [centered_cubic_pair hν hg he,show 24/ν^4=24*(1/ν^2)^2 by ring]
  apply cubic_envelope (hc i) (hc j) (bare_green_positive hν hg i j) u
  · rw [show 3*(1/ν^2)=3/ν^2 by ring]
    exact r
  · rw [show 3*(1/ν^2)=3/ν^2 by ring]
    exact s
  · refine ⟨odd_pair_positive hν hg he i j 1 1,?_⟩
    rw [show 15*(1/ν^2)^2=15/ν^4 by ring]
    linarith only [t,p.2,q.2]


end
end SlabHeat3D
