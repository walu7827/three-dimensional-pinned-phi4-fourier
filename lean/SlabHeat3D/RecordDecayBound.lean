import SlabHeat3D.ShortContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
local notation "R" => I × I → ℂ

private theorem two_lengths (x y : R) {a b : ℝ}
    (h : cLength x≤Real.sqrt V*a) (k : cLength y≤Real.sqrt V*b) :
    (∑ z,‖x z‖*‖y z‖)≤V*(a*b) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun z => ‖x z‖) (fun z => ‖y z‖)).trans ?_
  exact (mul_le_mul h k (coeff_nonneg _) ((coeff_nonneg _).trans h)).trans_eq (by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt slab_volume_pos.le])

private theorem mean_estimate (x y z w : R) {a b d : ℝ}
    (h : cLength x≤Real.sqrt V*a) (k : cLength y≤Real.sqrt V*b)
    (p : 0≤d) (s : ∀ i,‖z i‖*‖w i‖≤d) :
    ‖fourMean x y z w‖≤a*b*d := by
  have v := slab_volume_pos (n:=n) (M:=M)
  rw [fourMean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,div_le_iff₀ v]
  calc
    _ ≤ ∑ i,‖x i*y i*z i*w i‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖x i‖*‖y i‖*d := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_mul,norm_mul,mul_assoc _ ‖z i‖]
      exact mul_le_mul_of_nonneg_left (s i) (by positivity)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (two_lengths x y h k) p).trans_eq (by ring)

/-- R5 (41). For the first term take one position entry in sup and
two in HS. For the second take both position entries in sup and the
two mixed brackets in HS. -/
theorem record_decay_bound (C P : Mat) {c f d : ℝ} (pc : 0≤c) (pf : 0≤f) (pd : 0≤d)
    (h : PairBound C c) (k : PairBound P f)
    (q : ∀ z,‖recordBracket C P false false z‖≤d) :
    ‖signedContraction C P‖≤
      6*(c*c*(d*(f*c*f)))+18*((c*f)*(f*c)*(d*d)) := by
  let Rb := recordBracket C P
  let Q := Rb false false
  have a : cLength Q≤Real.sqrt V*c := by
    simpa [Q,Rb,recordBracket] using pair_slice_length pc h false false
  have z := reverse_columns_pair k
  have b : cLength (Rb false true)≤Real.sqrt V*(c*f) := by
    simpa [Rb,recordBracket] using pair_slice_length (mul_nonneg pc pf)
      (matrix_pair_mul pc pf h (pair_transpose z)) false true
  have e : cLength (Rb true false)≤Real.sqrt V*(f*c) := by
    simpa [Rb,recordBracket] using pair_slice_length (mul_nonneg pf pc)
      (matrix_pair_mul pf pc k h) true false
  have w := matrix_pair_mul (mul_nonneg pf pc) pf (matrix_pair_mul pf pc k h) (pair_transpose z)
  have u := mean_estimate Q Q Q (Rb true true) a a (show 0≤d*(f*c*f) by positivity)
    (fun i => mul_le_mul (q i) (w.entry (energyIndex true i.1) (energyIndex true i.2))
      (norm_nonneg _) pd)
  have v := mean_estimate (Rb false true) (Rb true false) Q Q b e (mul_nonneg pd pd)
    (fun i => mul_le_mul (q i) (q i) (norm_nonneg _) pd)
  have t : fourMean Q Q (Rb false true) (Rb true false)=
      fourMean (Rb false true) (Rb true false) Q Q := by
    unfold fourMean
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  change ‖6*fourMean Q Q Q (Rb true true)+18*fourMean Q Q (Rb false true) (Rb true false)‖≤_
  rw [t]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  norm_num
  exact add_le_add (mul_le_mul_of_nonneg_left u (by norm_num))
    (mul_le_mul_of_nonneg_left v (by norm_num))

end
end SlabHeat3D
