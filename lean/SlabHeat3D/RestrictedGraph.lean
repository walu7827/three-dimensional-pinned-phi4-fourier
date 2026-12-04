import SlabHeat3D.OrderedWindow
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

/-- An arbitrary measurable cut on the five original times, after summing
the full signed graph. The set can in particular depend on both lag signs. -/
def restrictedRecord (V : VType) (ε : ℝ) (S : Set FiveTimes) (T : ℝ) :=
  (pairFactor M ε:ℂ)*(∫ p in S, orderDensity V T p)

def restrictedMiddle (V : VType) (ε : ℝ) (S : Set FiveTimes) (z a b : ℝ) :=
  ∫ y in a..b, (middleWeight y:ℂ)*restrictedRecord V ε S (y/z)

def lagCut (S : Set (ℝ × ℝ)) : Set FiveTimes :=
  {p | (p.2.1-p.2.2.2.2,p.2.2.1-p.2.2.2.1) ∈ S}

theorem lag_cut_measurable {S : Set (ℝ × ℝ)} (m : MeasurableSet S) : MeasurableSet (lagCut S) :=
  m.preimage (show Measurable (fun p : FiveTimes => (p.2.1-p.2.2.2.2,p.2.2.1-p.2.2.2.1)) by fun_prop)

theorem lag_cut_exact (S : Set (ℝ × ℝ)) (x y d e h : ℝ) :
    fromLag (x,y,d,e,h) ∈ lagCut S ↔ (x,y) ∈ S := by
  have m : max d 0-max (-d) 0=d := by
    rcases le_total 0 d with a|a
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a)]; ring
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a)]; ring
  simp only [lagCut,fromLag,mem_setOf_eq]
  rw [show e+max d 0-(e+max (-d) 0+(d-x))=x by linarith,
    show e+max d 0+(y-d)-(e+max (-d) 0)=y by linarith]

theorem order_joint (V : VType) : Measurable (Function.uncurry (orderDensity V)) := by
  let S := {p : ℝ × FiveTimes | p.2 ∈ orderDomain p.1}
  have m : MeasurableSet S := by
    unfold S orderDomain trackDomain
    simp only [Set.mem_Ioo,setOf_and]
    measurability
  have c : Continuous (orderedSum V) := continuous_finset_sum _ fun w _ =>
    Complex.continuous_ofReal.comp (ordered_continuous V w)
  have b : Measurable (fun p : ℝ × FiveTimes => ((1-p.2.1/p.1:ℝ):ℂ)*orderedSum V p.2) := by
    have := c.measurable
    fun_prop
  exact b.indicator m

theorem restricted_measurable (V : VType) (ε : ℝ) {S : Set FiveTimes} (m : MeasurableSet S) :
    Measurable (restrictedRecord V ε S) := by
  unfold restrictedRecord
  apply measurable_const.mul
  simp_rw [←integral_indicator m]
  apply measurable_slice
  exact (order_joint V).indicator (m.preimage measurable_snd)

theorem restricted_all (V : VType) (ε z a b : ℝ) :
    restrictedMiddle V ε Set.univ z a b=(orderedMiddle V ε z a b:ℂ) := by
  unfold restrictedMiddle orderedMiddle
  rw [←intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul,record_order_integral,restrictedRecord,setIntegral_univ]


end
end SlabHeat3D
