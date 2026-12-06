import SlabHeat3D.ClockPullback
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrate_slice {α : Type} [MeasureSpace α] (s : Set α) (m : MeasurableSet s)
    {f g : α → E} (a : ∀ p ∈ s, f p=g p) (b : ∀ p ∉ s, f p=0) :
    (∫ p, f p)=∫ p in s, g p := by
  rw [← integral_indicator m]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    by_cases h : p ∈ s
    · rw [indicator_of_mem h,a p h]
    · rw [indicator_of_notMem h,b p h]

theorem lag_fubini {f : FiveTimes → E} (i : Integrable f volume) :
    (∫ p, f p)=∫ x, ∫ y, ∫ d, ∫ z : ℝ × ℝ, f (x,y,d,z) := by
  change Integrable f (volume.prod (volume.prod (volume.prod volume))) at i
  rw [show (volume : Measure FiveTimes)=volume.prod (volume.prod (volume.prod volume)) from rfl,
    integral_prod f i]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae] with x j
  rw [integral_prod _ j]
  apply integral_congr_ae
  filter_upwards [j.prod_right_ae] with y k
  exact integral_prod _ k

theorem box_integral (f : FiveTimes → E) {L : ℝ} (hl : 0≤L)
    (i : Integrable ((lagBox L).indicator f) volume) :
    (∫ p, (lagBox L).indicator f p)=∫ x in -L..L, ∫ y in x..L, ∫ d in x..y,
      ∫ z, f (x,y,d,z) ∂outerTimes := by
  rw [lag_fubini i,intervalIntegral.integral_of_le (neg_le_self hl),integral_Ioc_eq_integral_Ioo]
  apply integrate_slice _ measurableSet_Ioo
  · intro x hx
    rw [intervalIntegral.integral_of_le hx.2.le,integral_Ioc_eq_integral_Ioo]
    apply integrate_slice _ measurableSet_Ioo
    · intro y hy
      rw [intervalIntegral.integral_of_le hy.1.le,integral_Ioc_eq_integral_Ioo]
      apply integrate_slice _ measurableSet_Ioo
      · intro d hd
        rw [outerTimes,positiveTimes,Measure.prod_restrict]
        apply integrate_slice _ (measurableSet_Ioi.prod measurableSet_Ioi)
        · intro z hz
          exact indicator_of_mem (show (x,y,d,z) ∈ lagBox L from ⟨hx,hy,hd,hz⟩) _
        · intro z hz
          exact indicator_of_notMem (show (x,y,d,z) ∉ lagBox L from fun h => hz h.2.2.2) _
      · intro d hd
        have k (z : ℝ × ℝ) : (lagBox L).indicator f (x,y,d,z)=0 :=
          indicator_of_notMem (show (x,y,d,z) ∉ lagBox L from fun h => hd h.2.2.1) _
        simp only [k,integral_zero]
    · intro y hy
      have k (d : ℝ) (z : ℝ × ℝ) : (lagBox L).indicator f (x,y,d,z)=0 :=
        indicator_of_notMem (show (x,y,d,z) ∉ lagBox L from fun h => hy h.2.1) _
      simp only [k,integral_zero]
  · intro x hx
    have k (y d : ℝ) (z : ℝ × ℝ) : (lagBox L).indicator f (x,y,d,z)=0 :=
      indicator_of_notMem (show (x,y,d,z) ∉ lagBox L from fun h => hx h.1) _
    simp only [k,integral_zero]


theorem lag_integral (V : VType) {T L : ℝ} (hl : 0≤L)
    (i : Integrable (lagDensity V T L) volume) :
    (∫ p, lagDensity V T L p)=∫ x in -L..L, lagRow V signedPorts T L x :=
  box_integral (fun p => windowDensity V signedPorts T p.1 p.2.1 p.2.2.1 p.2.2.2) hl i

end
end SlabHeat3D
