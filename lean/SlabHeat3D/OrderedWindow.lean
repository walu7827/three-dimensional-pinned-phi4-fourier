import SlabHeat3D.OriginalGraph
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

theorem lag_change (V : VType) {T L : ℝ} (ht : 0<T) (hl : T≤L) :
    Integrable (lagDensity V T L) volume ∧
    (∫ p, orderDensity V T p)=(∫ p, lagDensity V T L p) := by
  have i := order_density_integrable V T
  rw [←clock_pullback V ht hl]
  refine ⟨clock_preserving.integrable_comp_of_integrable i,?_⟩
  have a : AEStronglyMeasurable (orderDensity V T) (Measure.map fromLag volume) := by
    rw [clock_preserving.map_eq]
    exact i.aestronglyMeasurable
  have e := integral_map clock_preserving.measurable.aemeasurable a
  rw [clock_preserving.map_eq] at e
  exact e

theorem pair_factor_eq (M : ℕ) (ε : ℝ) : pairFactor M ε=162*ε^4/(M:ℝ)^2 := by
  unfold pairFactor
  ring

theorem original_record_eq (V : VType) (ε : ℝ) {T L : ℝ} (ht : 0<T) (hl : T≤L) :
    (orderedRecord V ε T:ℂ)=recordCross V signedPorts ε T L := by
  obtain ⟨i,e⟩ := lag_change V ht hl
  rw [record_order_integral,pair_factor_eq,e,lag_integral V (ht.le.trans hl) i]
  rfl

theorem original_middle_eq (V : VType) (ε : ℝ) {a b z L : ℝ} (ha : 0<a) (hab : a≤b)
    (hz : 0<z) (hb : b≤L*z) :
    (orderedMiddle V ε z a b:ℂ)=middleCross V signedPorts ε z a b L := by
  rw [orderedMiddle,←intervalIntegral.integral_ofReal,middleCross]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro y hy
  dsimp only
  rw [Complex.ofReal_mul,original_record_eq V ε (div_pos (ha.trans_le hy.1) hz)
    ((div_le_iff₀ hz).mpr (hy.2.trans hb))]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem original_middle_bound {a b z L : ℝ} (ha : 0<a) (hab : a≤b)
    (hz : 0<z) (hb : b≤L*z) :
    IntervalIntegrable (fun y => middleWeight y*orderedRecord U ε (y/z)) volume a b ∧
    |orderedMiddle U ε z a b| ≤
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L := by
  have l : 0≤L := (div_pos (ha.trans_le hab) hz).le.trans ((div_le_iff₀ hz).mpr hb)
  obtain ⟨i,k⟩ := middle_cross_bound (n := n) hν hg hε hs (signed_ports_bound M) ha hab hz l
  rw [←original_middle_eq U ε ha hab hz hb,Complex.norm_real,Real.norm_eq_abs] at k
  refine ⟨?_,k⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at i ⊢
  apply i.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  change Complex.re ((middleWeight y:ℂ)*recordCross U signedPorts ε (y/z) L)=_
  rw [←original_record_eq U ε (div_pos (ha.trans hy.1) hz) ((div_le_iff₀ hz).mpr (hy.2.trans hb)),
    ←Complex.ofReal_mul,Complex.ofReal_re]


end
end SlabHeat3D
