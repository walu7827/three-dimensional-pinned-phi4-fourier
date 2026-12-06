import SlabHeat3D.ReturnColumnBound
import SlabHeat3D.ReturnSeparation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
open ProbabilityTheory

theorem return_finite_cost {x : ℝ → ℂ} {K T : ℝ} (ht : 0≤T) (cx : Continuous x)
    (bx : ∀ t,0≤t → ‖x t‖≤K) (ξ : ℝ) :
    ‖∫ t in Ioc 0 T,portPhase ξ t*x t‖≤T*K := by
  refine (force_phase_mass x _ _).trans ?_
  have h : (∫ t in Ioc 0 T,‖x t‖)≤∫ _t in Ioc (0:ℝ) T,K :=
    integral_mono_ae cx.norm.integrableOn_Ioc (integrable_const _)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t u => bx t u.1.le)
  simpa only [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht,smul_eq_mul] using h

def returnTimeCost (ν : ℝ) := 18*(1/ν)*(1/ν^2)+18*(1/ν^2)*(1/ν^2)

/-- Both time bounds in R12 §3, including the endpoint at T. No factor
depending on the number of sites appears in the diagonal coefficient. -/
theorem return_diagonal_bound {d : I → ℂ} {m T : ℝ} (hm : 0≤m) (hd : ∀ i,‖d i‖≤m)
    (ht : 0≤T) (ξ : ℝ) (l : I) :
    ‖returnDiagonal W d T ξ l‖≤returnTimeCost ν*m*min T (1+|ξ| *T) := by
  let K := 18*m*(1/ν^2)*(1/ν^2)
  let J₀ := 18*m*(1/ν)*(1/ν^2)
  have p : 0≤K := by unfold K; positivity
  have q : 0≤J₀ := by unfold J₀; positivity
  have c : Continuous (returnRate W d l) :=
    (force_pair_continuous W _ _ _).const_mul _
  have a := return_primitive_deriv hν he hs d l
  have b := continuous_iff_continuousAt.mpr fun t => (a t).continuousAt
  have f (t) (h : 0≤t) := return_time_bounds hν he hs hm hd l h
  have k := return_finite_cost ht b (fun t h => (f t h).2) ξ
  have j := return_finite_cost ht c (fun t h => (f t h).1) ξ
  have z := congrArg norm (force_clock_finite a c ht ξ)
  have o := (norm_sub_le (returnPrimitive W d l 0)
    (portPhase ξ T*returnPrimitive W d l T)).trans (add_le_add (f 0 le_rfl).2
      (by simpa only [norm_mul,port_phase_unit,one_mul] using (f T ht).2 :
        ‖portPhase ξ T*returnPrimitive W d l T‖≤K))
  have g := z.le.trans ((norm_add_le _ _).trans (add_le_add o (le_refl _)))
  rw [norm_mul,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at g
  have r : 2*‖returnDiagonal W d T ξ l‖≤K+K+|ξ| * (T*K) :=
    g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (abs_nonneg _)))
  rw [show returnTimeCost ν*m=J₀+K by unfold returnTimeCost J₀ K; ring,
    mul_min_of_nonneg _ _ (add_nonneg q p)]
  refine le_min ?_ ?_
  · exact j.trans (by change T*J₀≤_; nlinarith [mul_nonneg ht p])
  · have l₁ : 0≤J₀*(1+|ξ| *T) := by positivity
    have l₂ : 0≤|ξ| * (T*K) := by positivity
    linarith

end
end SlabHeat3D
