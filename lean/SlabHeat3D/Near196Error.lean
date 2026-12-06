import SlabHeat3D.Near196Finite
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
open Matrix

theorem fresh_norm196 {t : ℝ} (ht : 0≤t) (c : Bool) :
    ‖(freshMatrix192 U t c : Mat)‖≤readingScale ν ^ 2 := by
  rw [fresh_product192,sq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [transpose_norm192]
  exact mul_le_mul (row_norm192 p a s le_rfl false) (row_norm192 p a s ht c)
    (norm_nonneg (rowMatrix192 U t c)) (reading_scale_pos ν).le

private theorem split196 (B F G A : Mat) (D L : Rows) (H : I → X) :
    contact196 B F G D H-contact196 B A G L H=
      contact196 B (F-A) G D H+contact196 B A G (D-L) H := by
  funext v
  simp only [contact196,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    attachLeg,Matrix.sub_apply,Complex.ofReal_sub,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- R22 (196). Localize one read in the pointwise product. Its support
already restricts the birth site. Keep the other read exact. The two
errors use the full row operators before any displacement expansion. -/
theorem gap196 {B t C T δ : ℝ} (ht : 0≤t)
    (P : ComplexSlots J (k+3) →ₗ[ℂ] ℂ)
    (hP : ∀ K,‖P K‖≤readCost196 B (k+3)*layerSize K)
    (b c : Bool) (H : I → X) (mass : stack194 (fun i => layerSize (H i))≤T)
    {A : Mat} {L : Rows} (ha : ‖A‖≤readingScale ν^2+1)
    (ef : ‖freshMatrix192 U t b-A‖≤δ)
    (h : ‖Matrix.of (initialReading U t)‖≤C)
    (ed : ‖Matrix.of (initialReading U t)-oldRow192 U L‖≤δ) :
    ‖P (contact196 U (freshMatrix192 U t b) (freshMatrix192 U t c)
        (Matrix.of (initialReading U t)) H)-
      P (contact196 U A (freshMatrix192 U t c) (oldRow192 U L) H)‖≤
      δ*(readCost196 B (k+3)*readingScale ν^4*(C+(readingScale ν^2+1))*T) := by
  have rp : 0≤readCost196 B (k+3) := by unfold readCost196; positivity
  have g := fresh_norm196 (n:=n) (M:=M) p a s ht c
  have u (F : Mat) (D : Rows) :=
    (hP _).trans (mul_le_mul_of_nonneg_left (contact_size196 p a s F (freshMatrix192 U t c) D H) rp)
  have z (F : Mat) (D : Rows) {f d : ℝ} (hf : ‖F‖≤f) (hd : ‖D‖≤d) :
      ‖P (contact196 U F (freshMatrix192 U t c) D H)‖≤
        readCost196 B (k+3)*(readingScale ν^2*(f*readingScale ν^2*d)*T) := by
    refine (u F D).trans (mul_le_mul_of_nonneg_left ?_ rp)
    have fp := (norm_nonneg F).trans hf
    have dp' := (norm_nonneg D).trans hd
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hf g (norm_nonneg _) fp) hd (norm_nonneg _) (by positivity))
      (sq_nonneg _)) mass (stack_pos194 _) (by positivity)
  rw [←map_sub,split196,map_add]
  exact (norm_add_le _ _).trans ((add_le_add (z _ _ ef h) (z _ _ ha ed)).trans_eq (by ring))

end
end SlabHeat3D.EulerSum
