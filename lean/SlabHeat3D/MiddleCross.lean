import SlabHeat3D.WindowTriangle
import SlabHeat3D.MiddleWeight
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

def middleCross (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (ε z a b L : ℝ) :=
  ∫ y in a..b, (middleWeight y:ℂ)*recordCross V W ε (y/z) L

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem record_cross_bound {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {T L : ℝ} (ht : 0<T) (hl : 0≤L) :
    ‖recordCross U W ε T L‖ ≤
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L := by
  have p : 0≤162*ε^4/(M:ℝ)^2 := by positivity
  rw [recordCross,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  apply (mul_le_mul_of_nonneg_left (triangle_integral hν hg hε hs w ht hl).2 p).trans_eq
  have m : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  field_simp

/-- Round 3 (21) in the lag coordinates, including the outer record average. -/
theorem middle_cross_bound {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {a b z L : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) (hl : 0≤L) :
    IntervalIntegrable (fun y => (middleWeight y:ℂ)*recordCross U W ε (y/z) L) volume a b ∧
    ‖middleCross U W ε z a b L‖ ≤
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L := by
  have h := fun t (p : 0<t) => record_cross_bound (n := n) hν hg hε hs w p hl
  exact middle_control ha hab hz ((norm_nonneg _).trans (h 1 one_pos))
    (record_measurable U W ε L) h

/-- Uniform in the outer window, the scale z, the lag cutoff and every
contractive receiver. The ordered-time substitution is a separate task. -/
theorem middle_cross_decay {ν B A D : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4), ε^2*n≤D →
    ∀ L : ℝ, 0≤L → L≤B*n →
    ∀ a b z : ℝ, 0<a → a≤b → 0<z →
    ∀ W : BathPort M → BathPort M → ℂ, PairBound W 1 →
      let V := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      ‖middleCross V W ε z a b L‖≤C*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_triangle_decay (D := D) hν hb ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst hn aspect ε hε he hs scale L l r a b z i j t W w
  exact (middle_cross_bound (n := n) hν (by norm_num : (0:ℝ)≤1) hε hs w i j t l).2.trans
    (h n M hn aspect ε hε he hs scale L l r)


end
end SlabHeat3D
