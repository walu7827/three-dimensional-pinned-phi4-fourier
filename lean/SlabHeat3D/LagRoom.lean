import SlabHeat3D.LagSection
import SlabHeat3D.OrderedLagVolume
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- At most r units of ordered time remain in the direction of propagation.
The two endpoint conventions correspond to the same half-open time window. -/
def LagRoom (s : Bool) (r : ℝ) (f : ParityTimeSpace T) : Prop :=
  ∀ᵐ t ∂W(T), f t ≠ 0 → (if s then t≤r else T-t<r)

theorem lag_room_full (s : Bool) (f : ParityTimeSpace T) : LagRoom s T f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> intro _ <;> linarith [ht.1,ht.2]

theorem lag_room_empty {s : Bool} {r : ℝ} {f : ParityTimeSpace T}
    (h : LagRoom s r f) (hr : r≤0) : f=0 := by
  apply Lp.ext
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc,Lp.coeFn_zero slabParity 2 W(T)] with t a ht e
  rw [e,Pi.zero_apply]
  by_contra hn
  specialize a hn
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at a <;> linarith [ht.1,ht.2]

theorem lag_room_step (p : 0<ν) (ℓ : ℝ) {s : Bool} {r : ℝ} {f : ParityTimeSpace T}
    (h : LagRoom s r f) (w : ℝ) : LagRoom s (r-w) (lagSection p ℓ s f w) := by
  filter_upwards [lag_section_ae p ℓ s f w,window_shift_ae h (lagOffset s w)] with t e a
  intro ne
  rw [e,lagValue,timeExtend] at ne
  by_cases ht : t+lagOffset s w ∈ Ioc 0 T
  · rw [indicator_of_mem ht] at ne
    specialize a ht (fun z => ne (by rw [z,map_zero]))
    cases s <;> simp only [lagOffset,Bool.false_eq_true,↓reduceIte] at a ⊢ <;> linarith
  · exact (ne (by rw [indicator_of_notMem ht,map_zero])).elim

end
end SlabHeat3D
