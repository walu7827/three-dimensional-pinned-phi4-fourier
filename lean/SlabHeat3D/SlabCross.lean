import SlabHeat3D.TimeCross
import SlabHeat3D.SignedBubbles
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

def crossDensity (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ)
    (a b x y r s l k ξ : ℝ) :=
  timeCross (qpLeg V a) (qpLeg V b) (bubbleGrid V x) (bubbleGrid V y)
    (sendTrace V) (receiveTrace V) signedPorts W r s l k ξ

def frequencyCross (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ)
    (a b x y r s l k ξ : ℝ) :=
  siteCross (qpLeg V a) (qpLeg V b) (bubbleGrid V x) (bubbleGrid V y)
    (portKernel (sendTrace V) signedPorts r s ξ) (portKernel (receiveTrace V) W l k ξ)

def crossMajorant (ν : ℝ) (V : Matrix I I ℝ) (x y : ℝ) :=
  (((n:ℝ)+1)*(M:ℝ)^2)/(4*ν^4)*slabBubble V |x| * slabBubble V |y|

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- Exact common-frequency representation and an absolute integral
bound with the same single volume factor as the matrix contraction. -/
theorem slab_cross_integral {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {a b r s l k : ℝ} (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) (hs' : 0≤s)
    (hl : 0≤l) (hk : 0≤k) (x y ξ : ℝ) :
    let Z := crossDensity U W a b x y r s l k ξ
    Integrable Z outerTimes ∧ (∫ z, Z z ∂outerTimes)=frequencyCross U W a b x y r s l k ξ ∧
    (∫ z, ‖Z z‖ ∂outerTimes)≤crossMajorant ν U x y := by
  intro Z
  obtain ⟨i,e,c⟩ := time_cross_bound (send_energy hν hg hε hs) (receive_energy hν hg hε hs)
    (signed_ports_bound M) w hr hs' hl hk ξ (qpLeg U a) (qpLeg U b) (bubbleGrid U x) (bubbleGrid U y)
  refine ⟨i,e,c.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (slab_cross_cost hν hg hε hs ha hb x y)
    (by positivity : 0≤1/(2*ν^2)*(1/2))).trans_eq
  unfold crossMajorant
  ring

theorem frequency_cross_bound {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {a b r s l k : ℝ} (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) (hs' : 0≤s)
    (hl : 0≤l) (hk : 0≤k) (x y ξ : ℝ) :
    ‖frequencyCross U W a b x y r s l k ξ‖≤crossMajorant ν U x y := by
  obtain ⟨_,e,c⟩ := slab_cross_integral hν hg hε hs w ha hb hr hs' hl hk x y ξ
  rw [←e]
  exact (norm_integral_le_integral_norm _).trans c

end
end SlabHeat3D
