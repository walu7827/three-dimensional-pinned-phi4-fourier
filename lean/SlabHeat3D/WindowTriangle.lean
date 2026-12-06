import SlabHeat3D.WindowBound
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

def lagSegment (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (T x y : ℝ) :=
  ∫ d in x..y, windowBlock V W T x y d

def lagRow (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (T L x : ℝ) :=
  ∫ y in x..L, lagSegment V W T x y

def recordCross (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (ε T L : ℝ) :=
  ((162*ε^4/(M:ℝ)^2 : ℝ):ℂ)*(∫ x in -L..L, lagRow V W T L x)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem segment_measurable (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) {T x y : Ω → ℝ}
    (ht : Measurable T) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun p => lagSegment V W (T p) (x p) (y p) := by
  unfold lagSegment
  apply measurable_moving hx hy
  exact block_measurable V W (ht.comp measurable_fst) (hx.comp measurable_fst)
    (hy.comp measurable_fst) measurable_snd

theorem row_measurable (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) {T L x : Ω → ℝ}
    (ht : Measurable T) (hl : Measurable L) (hx : Measurable x) :
    Measurable fun p => lagRow V W (T p) (L p) (x p) := by
  unfold lagRow
  apply measurable_moving hx hl
  exact segment_measurable V W (ht.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

theorem record_measurable (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (ε L : ℝ) :
    Measurable fun T => recordCross V W ε T L := by
  unfold recordCross
  apply measurable_const.mul
  apply measurable_moving measurable_const measurable_const
  exact row_measurable V W measurable_fst measurable_const measurable_snd

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem row_bound {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {T L x : ℝ} (ht : 0<T) (hx : x≤L) :
    IntervalIntegrable (lagSegment U W T x) volume x L ∧
    ‖lagRow U W T L x‖ ≤ ∫ y in x..L, (y-x)*crossMajorant ν U x y := by
  have c := bubble_continuous U
  exact interval_control hx (segment_measurable U W measurable_const measurable_const measurable_id)
    (by unfold crossMajorant; fun_prop)
    (fun _ hy => (segment_bound hν hg hε hs w ht hy.1).2)

theorem triangle_integral {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {T L : ℝ} (ht : 0<T) (hl : 0≤L) :
    IntervalIntegrable (lagRow U W T L) volume (-L) L ∧
    ‖∫ x in -L..L, lagRow U W T L x‖ ≤
      (((n:ℝ)+1)*(M:ℝ)^2)/(4*ν^4)*bubbleTriangle (slabBubble U) L := by
  have c := bubble_continuous U
  have b := upper_continuous L (F := fun x y => (y-x)*crossMajorant ν U x y)
    (by unfold Function.uncurry crossMajorant; fun_prop)
  obtain ⟨i,h⟩ := interval_control (neg_le_self hl)
    (row_measurable U W measurable_const measurable_const measurable_id) b
    (fun _ hx => (row_bound hν hg hε hs w ht hx.2).2)
  refine ⟨i,h.trans_eq ?_⟩
  unfold bubbleTriangle upperIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  unfold crossMajorant
  ring


end
end SlabHeat3D
