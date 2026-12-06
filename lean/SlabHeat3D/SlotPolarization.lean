import SlabHeat3D.SectorMetric
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X]
local notation "Arr" => SlotArray (SlabCoord X)

theorem slot_size_positive {V : ℝ} (hv : 0<V) {a : Arr d} (ha : a≠0) : 0<slotSize V a := by
  have p : 0<slotSq a := by
    obtain ⟨t,h⟩ := Function.ne_iff.mp ha
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (show a t≠0 from h))
      (single_le_sum (f:=fun u => (a u)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
  rw [slotSize,slot_metric_self]
  positivity

theorem slot_metric_mix (V x y : ℝ) (a b c : Arr d) :
    slotMetric V (x • a+y • b) c=x*slotMetric V a c+y*slotMetric V b c := by
  simp only [slotMetric,slotPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

omit [Fintype X] in
private theorem mixSquare (B : Arr d → Arr d → ℝ)
    (s : ∀ a b,SlotSymmetric a → SlotSymmetric b → B a b=B b a)
    (l : ∀ x y a b c,B (x • a+y • b) c=x*B a c+y*B b c)
    {a b : Arr d} (ha : SlotSymmetric a) (hb : SlotSymmetric b) (x y : ℝ) :
    B (x • a+y • b) (x • a+y • b)=x^2*B a a+2*x*y*B a b+y^2*B b b := by
  have t : SlotSymmetric (x • a+y • b) := by
    intro p u
    simp only [Pi.add_apply,Pi.smul_apply,ha p,hb p]
  rw [l,s a _ ha t,s b _ hb t,l,l,s b a hb ha]
  ring

theorem position_polarization {V δ : ℝ} (hv : 0<V) (hδ : 0≤δ)
    (B : Arr d → Arr d → ℝ)
    (s : ∀ a b,SlotSymmetric a → SlotSymmetric b → B a b=B b a)
    (l : ∀ x y a b c,B (x • a+y • b) c=x*B a c+y*B b c)
    (p : ∀ a,SlotSymmetric a → PositionOnly a → |B a a|≤δ*slotMetric V a a)
    (a b : Arr d) (ha : SlotSymmetric a) (hb : SlotSymmetric b) (pa : PositionOnly a) (pb : PositionOnly b) :
    |B a b|≤δ*slotSize V a*slotSize V b := by
  have z (c : Arr d) : B 0 c=0 := by simpa using l 0 0 a b c
  have n : 0≤δ*slotSize V a*slotSize V b :=
    mul_nonneg (mul_nonneg hδ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  by_cases u : a=0
  · rw [u,z,abs_zero]; exact u ▸ n
  by_cases v : b=0
  · rw [s a b ha hb,v,z,abs_zero]; exact v ▸ n
  have f := slot_size_positive hv u
  have g := slot_size_positive hv v
  have q (x y : ℝ) := p (x • a+y • b)
    (fun r t => by simp only [Pi.add_apply,Pi.smul_apply,ha r,hb r])
    (fun t h => by simp [pa t h,pb t h])
  have w (x y : ℝ) := abs_le.mp (q x y)
  have m (x y : ℝ) :
      slotMetric V (x • a+y • b) (x • a+y • b)=
        x^2*slotSize V a^2+2*x*y*slotMetric V a b+y^2*slotSize V b^2 := by
    rw [slot_size_sq hv,slot_size_sq hv]
    exact mixSquare (slotMetric V) (fun a b _ _ => by rw [slotMetric,slotMetric,slot_pair_comm])
      (slot_metric_mix V) ha hb x y
  have r := w (slotSize V b) (slotSize V a)
  have t := w (slotSize V b) (-slotSize V a)
  rw [mixSquare B s l ha hb,m] at r t
  have k : 0<4*slotSize V b*slotSize V a := by positivity
  apply abs_le.mpr
  constructor
  · exact le_of_mul_le_mul_left (by linarith only [r.1,t.2]) k
  · exact le_of_mul_le_mul_left (by linarith only [r.2,t.1]) k


end
end SlabHeat3D
