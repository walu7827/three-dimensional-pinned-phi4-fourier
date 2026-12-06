import SlabHeat3D.Four148Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

/-- The two mixed connected contractions of R17 §3. The original
time interval and real frequency are arbitrary within the decay window.
The constant is independent of the volume and of both endpoints. -/
theorem r17_mixed148 {A : Mat} {L T C D : ℝ} (k : 0≤D) (h : PairBound A D)
    (l : 0≤L) (c : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {r : ℕ} (hr : r=2 ∨ r=3) (ξ : ℝ) :
    let X := raw148 U A L T ξ
    let b := ε*fourCost148 ν C D r*13
    layerSize (collect148 X (connected148 U G r) 2)≤b ∧
    Real.sqrt (testPower ν 1 ε (piece148 U G X (connected148 U G r)))≤
      Real.sqrt (returnGramCost ν*2)*b := by
  intro X b
  have z := mul_nonneg a (fourCost148_nonneg p c D r)
  have e : layerSize (collect148 X (connected148 U G r) 2)≤b := by
    let F := fun t => collect148 (labelledSixth U A t) (connected148 U G r) 2
    have w : collect148 X (connected148 U G r) 2=
        fun y => ∫ t in Ioc L T,portPhase ξ t*F t y := by
      funext y
      rw [←integral_Icc_eq_integral_Ioc]
      exact four148_integral _ _ _ _ _ _ _ _
    rw [w,layerSize,div_eq_inv_mul]
    refine (long44_integrate (n:=n) (M:=M) l z F (four148_cont _ _ _ _) ?_ ξ).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))) z)
    intro t ht
    have u := pointFour148_size p a s k h (l.trans ht.1.le) c
      (fun v hv => decay v ⟨hv.1,hv.2.trans ht.2⟩) hr
    rw [layerSize,div_le_iff₀ (Real.sqrt_pos.mpr slab_volume_pos)] at u
    exact u.trans_eq (by ring)
  refine ⟨e,(Real.sqrt_le_sqrt (return_quadratic_power p a s _)).trans ?_⟩
  have q : 0≤returnGramCost ν := (Real.exp_pos _).le
  rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _)]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
