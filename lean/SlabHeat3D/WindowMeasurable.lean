import SlabHeat3D.RecordTimes
import SlabHeat3D.MovingWindow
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

variable {Ω : Type*} [MeasurableSpace Ω]
set_option maxHeartbeats 800000

theorem window_measurable (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ)
    {T x y d : Ω → ℝ} {z : Ω → ℝ × ℝ}
    (ht : Measurable T) (hx : Measurable x) (hy : Measurable y)
    (hd : Measurable d) (hz : Measurable z) :
    Measurable fun p => windowDensity V W (T p) (x p) (y p) (d p) (z p) := by
  have q (i j : I) {f : Ω → ℝ} (hf : Measurable f) :
      Measurable fun p => qpLeg V (f p) i j := (qp_continuous V i j).measurable.comp hf
  have v (i j : I) {f : Ω → ℝ} (hf : Measurable f) :
      Measurable fun p => ppLeg V (f p) i j := (pp_continuous V i j).measurable.comp hf
  have b (i j : I) {f : Ω → ℝ} (hf : Measurable f) :
      Measurable fun p => bubbleGrid V (f p) i j := ((lag_measurable V i j).comp hf).pow_const 2
  unfold windowDensity crossDensity timeCross siteCross portEntry cPair sendTrace receiveTrace
  simp only [portPhase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul]
  unfold recordTent spanTime
  fun_prop (disch := aesop)

theorem block_measurable (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ)
    {T x y d : Ω → ℝ} (ht : Measurable T) (hx : Measurable x)
    (hy : Measurable y) (hd : Measurable d) :
    Measurable fun p => windowBlock V W (T p) (x p) (y p) (d p) := by
  haveI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  unfold windowBlock
  apply measurable_slice
  exact window_measurable V W (ht.comp measurable_fst) (hx.comp measurable_fst)
    (hy.comp measurable_fst) (hd.comp measurable_fst) measurable_snd


end
end SlabHeat3D
