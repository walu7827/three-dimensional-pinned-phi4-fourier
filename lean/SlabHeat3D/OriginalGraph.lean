import SlabHeat3D.TrackCompact
import SlabHeat3D.LagFubini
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

def pairFactor (M : ℕ) (ε : ℝ) := 4*(3*ε)^4/(2*(M:ℝ)^2)

/-- Round 1 (7), with both triangles open and the sum outside the integral. -/
def orderedGraph (V : VType) (ε u : ℝ) :=
  pairFactor M ε * ∑ w : PairIndex n M, ∫ p in trackDomain u,
    orderedTerm V w u p.1 p.2.1 p.2.2.1 p.2.2.2

def orderedRecord (V : VType) (ε T : ℝ) :=
  ∫ u in Ioo 0 T, (1-u/T)*orderedGraph V ε u

def orderedMiddle (V : VType) (ε z a b : ℝ) :=
  ∫ y in a..b, middleWeight y*orderedRecord V ε (y/z)

theorem term_integrable (V : VType) (w : PairIndex n M) (u : ℝ) :
    IntegrableOn (fun p : FourTimes => orderedTerm V w u p.1 p.2.1 p.2.2.1 p.2.2.2)
      (trackDomain u) :=
  track_integrable ((ordered_continuous V w).comp (continuous_const.prodMk continuous_id)) u

theorem graph_sum (V : VType) (ε u : ℝ) :
    (orderedGraph V ε u:ℂ)=(pairFactor M ε:ℂ)*(∫ p in trackDomain u, orderedSum V (u,p)) := by
  unfold orderedGraph orderedSum
  rw [← integral_finset_sum _ (fun w _ => term_integrable V w u),Complex.ofReal_mul,
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_sum]

theorem order_density_integrable (V : VType) (T : ℝ) :
    Integrable (orderDensity V T) volume := by
  apply order_integrable
  apply Continuous.mul (by fun_prop)
  apply continuous_finset_sum
  exact fun w _ => Complex.continuous_ofReal.comp (ordered_continuous V w)

theorem order_slice (V : VType) (ε T u : ℝ) :
    (pairFactor M ε:ℂ)*(∫ p : FourTimes, orderDensity V T (u,p)) =
      (Ioo 0 T).indicator (fun t => (((1-t/T)*orderedGraph V ε t:ℝ):ℂ)) u := by
  by_cases a : u ∈ Ioo 0 T
  · rw [indicator_of_mem a,Complex.ofReal_mul,graph_sum]
    have e : (fun p : FourTimes => orderDensity V T (u,p)) =
        (trackDomain u).indicator (fun p => ((1-u/T:ℝ):ℂ)*orderedSum V (u,p)) := by
      funext p
      by_cases b : p ∈ trackDomain u
      · exact (indicator_of_mem (show (u,p) ∈ orderDomain T from ⟨a,b⟩) _).trans
          (indicator_of_mem b (fun q => ((1-u/T:ℝ):ℂ)*orderedSum V (u,q))).symm
      · exact (indicator_of_notMem (show (u,p) ∉ orderDomain T from fun h => b h.2) _).trans
          (indicator_of_notMem b _).symm
    rw [e,integral_indicator (track_measurable u),integral_const_mul,mul_left_comm]
  · have e (p : FourTimes) : orderDensity V T (u,p)=0 :=
      indicator_of_notMem (show (u,p) ∉ orderDomain T from fun h => a h.1) _
    simp only [indicator_of_notMem a,e,integral_zero,mul_zero]

theorem record_integrable (V : VType) (ε T : ℝ) :
    IntegrableOn (fun u => (1-u/T)*orderedGraph V ε u) (Ioo 0 T) := by
  have h := order_density_integrable V T
  change Integrable _ ((volume : Measure ℝ).prod (volume : Measure FourTimes)) at h
  have k := (h.integral_prod_left.const_mul (pairFactor M ε:ℂ)).re
  apply (k.integrableOn (s := Ioo 0 T)).congr_fun _ measurableSet_Ioo
  intro u hu
  change Complex.re ((pairFactor M ε:ℂ)*(∫ p : FourTimes, orderDensity V T (u,p)))=_
  rw [order_slice,indicator_of_mem hu,Complex.ofReal_re]

theorem record_order_integral (V : VType) (ε T : ℝ) :
    (orderedRecord V ε T:ℂ)=(pairFactor M ε:ℂ)*(∫ p, orderDensity V T p) := by
  have h := order_density_integrable V T
  change Integrable _ ((volume : Measure ℝ).prod (volume : Measure FourTimes)) at h
  rw [Measure.volume_eq_prod ℝ FourTimes,integral_prod _ h,←integral_const_mul,
    orderedRecord,←integral_complex_ofReal,←integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (ae_of_all _ fun u => (order_slice V ε T u).symm)


end
end SlabHeat3D
