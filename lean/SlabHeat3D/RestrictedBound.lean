import SlabHeat3D.ClosedLagCut
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem restricted_record_bound {T L : ℝ} (ht : 0<T) (hl : 0≤L)
    {S : Set FiveTimes} (m : MeasurableSet S) (cut : T≤L ∨ S ⊆ lagSquare L) :
    ‖restrictedRecord U ε S T‖≤(162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L := by
  have i := cut_norm_control U ht m cut
  rw [lag_norm_change U ht hl] at i
  have h := positive_triangle_control ν U hl
    (fun x y d => ∫ z, ‖windowDensity U signedPorts T x y d z‖ ∂outerTimes)
    (fun _ _ _ a b => ⟨integral_nonneg (fun _ => norm_nonneg _),
      (window_integral hν hg hε hs (signed_ports_bound M) ht a b).2⟩)
  have p : 0≤162*ε^4/(M:ℝ)^2 := by positivity
  rw [restrictedRecord,pair_factor_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (i.trans h)) p).trans_eq
  have k : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  field_simp

/-- Round 3 (21), also for the closed lag cutoff with L smaller than the
longest record. The alternative b ≤ L*z includes every original time cut. -/
theorem restricted_middle_bound {a b z L : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) (hl : 0≤L)
    {S : Set FiveTimes} (m : MeasurableSet S) (cut : b≤L*z ∨ S ⊆ lagSquare L) :
    IntervalIntegrable (fun y => (middleWeight y:ℂ)*restrictedRecord U ε S (y/z)) volume a b ∧
    ‖restrictedMiddle U ε S z a b‖≤
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L := by
  let C := (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L
  have bound (y : ℝ) (h : y ∈ Icc a b) : ‖restrictedRecord U ε S (y/z)‖≤C :=
    restricted_record_bound hν hg hε hs (div_pos (ha.trans_le h.1) hz) hl m
      (cut.imp_left fun p => (div_le_iff₀ hz).mpr (h.2.trans p))
  have p : 0≤C := (norm_nonneg _).trans (bound a ⟨le_rfl,hab⟩)
  have c : Continuous middleWeight := by unfold middleWeight; fun_prop
  have r := restricted_measurable U ε m
  have h := interval_control hab (f := fun y => (middleWeight y:ℂ)*restrictedRecord U ε S (y/z))
    (by have := c.measurable; fun_prop) (c.mul (continuous_const (y := C))) (by
      intro y hy
      have q := ha.trans_le hy.1
      have k : 0≤middleWeight y := by unfold middleWeight; positivity
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
      exact mul_le_mul_of_nonneg_left (bound y hy) k)
  refine ⟨h.1,h.2.trans ?_⟩
  change (∫ y in a..b, middleWeight y*C)≤C
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_of_le_one_left p (middle_mass_le (ha.le.trans hab))


end
end SlabHeat3D
