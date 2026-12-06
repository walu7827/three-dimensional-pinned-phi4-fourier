import SlabHeat3D.Cross148Point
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
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def crossPairCost148 (ν C d : ℝ) :=
  4*(rowCost148 ν d^4*crossEdgeCost148 ν C d)

theorem crossPair148_size {A : Mat} {t C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (b : Kept148) (hb : count148 b.val=1) :
    layerSize (singlePair148 (diff148 U G H) (labelledSixth U A t) b)≤
      ε^2*crossPairCost148 ν C d*markDecay t := by
  obtain ⟨w,hw⟩ := (crossLabels148 b hb).2.1
  rw [crossPair148_point _ _ _ _ _ hb w hw]
  let K := rowCost148 ν d
  have r : 0≤K := by unfold K rowCost148; positivity
  have f : ReturnFrame (posQuartic148 U) K :=
    frameRaise148 (by simpa only [return_site_row] using return_position_frame (n:=n) (M:=M) p a s)
      (le_add_of_nonneg_right k)
  refine (sumQuartic148_size _ _ (ε^2*(K^4*crossEdgeCost148 ν C d)*markDecay t) ?_).trans_eq ?_
  · intro v _
    rw [layerSize,div_le_iff₀ (Real.sqrt_pos.mpr slab_volume_pos)]
    have g := legsFrame148 p a s k h ht v
    refine (attachCross148_size _ r f (g (takeFour148 b 2)) (g (takeFour148 b 3))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (crossEdge148_size p a s k h ht c decay v w) (mul_nonneg r r))
        (mul_nonneg r r)).trans_eq (by ring)
  · simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat,crossPairCost148,K]
    ring

theorem singlePair148_cont (V : Root) (D A : Mat) (b : Kept148) (y : Four) :
    Continuous (fun t => singlePair148 D (labelledSixth V A t) b y) := by
  refine continuous_finset_sum _ fun u _ => ?_
  by_cases h : u ∘ takeFour148 b=y
  · simp only [h,if_true]
    exact continuous_const.mul (labelled148_cont V A u)
  · simp only [h,if_false]
    exact continuous_const

/-- The integrable factor is (1+t)^(-14/13). In particular the
upper time endpoint contributes no power of the slab size. -/
theorem crossPair148_cut_size {A : Mat} {L T C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (c : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (b : Kept148) (hb : count148 b.val=1) (ξ : ℝ) :
    layerSize (singlePair148 (diff148 U G H) (raw148 U A L T ξ) b)≤
      ε^2*crossPairCost148 ν C d*13 := by
  let F := fun t => singlePair148 (diff148 U G H) (labelledSixth U A t) b
  have z : 0≤ε^2*crossPairCost148 ν C d := by
    have := crossEdgeCost148_nonneg p c k
    unfold crossPairCost148
    positivity
  have w : singlePair148 (diff148 U G H) (raw148 U A L T ξ) b=
      fun y => ∫ t in Ioc L T,portPhase ξ t*F t y := by
    funext y
    rw [←integral_Icc_eq_integral_Ioc]
    exact singlePair148_cut _ _ _ _ _ _ _ _
  rw [w,layerSize,div_eq_inv_mul]
  refine (long44_integrate (n:=n) (M:=M) l z F (singlePair148_cont _ _ _ _) ?_ ξ).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))) z)
  intro t ht
  have u := crossPair148_size p a s k h (l.trans ht.1.le) c
    (fun v hv => decay v ⟨hv.1,hv.2.trans ht.2⟩) b hb
  rw [layerSize,div_le_iff₀ (Real.sqrt_pos.mpr slab_volume_pos)] at u
  exact u.trans_eq (by ring)

end
end SlabHeat3D.EulerSum
