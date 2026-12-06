import SlabHeat3D.Cross148Chart
import SlabHeat3D.Cross148Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def crossEdge148 (V : Root) (D A : Mat) (t : ℝ) (v : Fin 4) (w : Fin 3) :=
  fun i l => link148 V A t v i l*crossed148 V D A t (pairedTail v w) i l

def crossEdgeCost148 (ν C d : ℝ) :=
  let k := rowCost148 ν d
  decayCost148 ν C*(k*(diffCost148 ν*k)+crossGap148 ν*k)

include p in
theorem diffCost148_nonneg : 0≤diffCost148 ν := by
  have x := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  exact mul_nonneg x (mul_nonneg (gap_cost44_nonneg p) x)

include p in
theorem crossEdgeCost148_nonneg {C d : ℝ} (c : 0<C) (k : 0≤d) :
    0≤crossEdgeCost148 ν C d := by
  have r : 0≤rowCost148 ν d := by unfold rowCost148; positivity
  have := decayCost148_nonneg (ν:=ν) c
  have := crossGap148_nonneg p
  have := diffCost148_nonneg p
  unfold crossEdgeCost148
  dsimp
  positivity

/-- R17 §2, second case. At most one of the two distinct labels
carries the input Hessian. Use the maximum of the ordinary edge
and the square sum of the other in the same product. -/
theorem crossEdge148_size {A : Mat} {t C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (v : Fin 4) (w : Fin 3) :
    rowHS (crossEdge148 U (diff148 U G H) A t v w)≤
      Real.sqrt Vol*(ε^2*crossEdgeCost148 ν C d*markDecay t) := by
  let K := rowCost148 ν d
  have r : 0≤K := by unfold K rowCost148; positivity
  have b := mul_nonneg (decayCost148_nonneg (ν:=ν) c) (mark_decay_pos ht).le
  have z := crossGap148_nonneg p
  have g := diffCost148_nonneg p
  unfold crossEdge148 crossEdgeCost148
  by_cases u : v=3
  · have e := crossed148_decay p a s A ht c decay _ (crossDistinct148 v w u)
    simp_rw [mul_comm (link148 _ _ _ _ _ _)]
    refine (edge44_small_factor (mul_nonneg (mul_nonneg z (sq_nonneg ε)) b) r e
      (linkFrame148 p a s k h ht v)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have q := mul_nonneg (mul_nonneg (sq_nonneg ε) b) (mul_nonneg r (mul_nonneg g r))
    unfold K at q ⊢
    linarith only [q]
  · have e (i l) : ‖link148 U A t v i l‖≤decayCost148 ν C*markDecay t := by
      rw [link148_native]
      exact decayFour148 p a s A ht c decay v u i _
    have f : ReturnFrame (posQuartic148 U) K :=
      frameRaise148 (by simpa only [return_site_row] using return_position_frame (n:=n) (M:=M) p a s)
        (le_add_of_nonneg_right k)
    have j := mul_nonneg r (mul_nonneg (mul_nonneg g (sq_nonneg ε)) r)
    have y := return_frame_flip j (framePair148 r (mul_nonneg g (sq_nonneg ε))
      f (labelFrame148 p a s k h ht (pairedTail v w)) (diff148_frame p a s))
    refine (edge44_small_factor b j e y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have q := mul_nonneg (mul_nonneg (sq_nonneg ε) b) (mul_nonneg z r)
    unfold K at q ⊢
    linarith only [q]

end
end SlabHeat3D.EulerSum
