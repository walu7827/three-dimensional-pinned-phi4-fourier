import SlabHeat3D.FirstOscillation
import SlabHeat3D.IntervalCut
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def oscCost : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*oscCost k+4

theorem osc_cost_nonneg (k : ℕ) : 0≤oscCost k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [oscCost]; positivity

/-- One physical length scale d is used in all steps. At order one the
extra hypothesis comes from the preceding second derivative bound. -/
theorem osc_induction {k : ℕ} (hk : 1≤k) {a b d t : ℝ} {f : ℝ → ℝ}
    (hab : a≤b) (hd : 0<d) (ht : 0<t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤t*d^k*|lineD k f x|)
    (first : k=1 → ∀ x ∈ Icc a b, lineD 2 f x≠0) :
    ‖∫ x in a..b, osc t f x‖≤oscCost k*d := by
  induction k, hk using Nat.le_induction generalizing a b with
  | base =>
    have q : oscCost 1=4 := by norm_num [oscCost]
    rw [q]
    exact first_oscillation hab ht h (by simpa only [pow_one,lineD] using l) (first rfl)
  | succ k hk ih =>
    obtain ⟨c,hc,v⟩ := lower_off_cut hab hd ht h l
    rw [oscCost,show (2*oscCost k+4)*d=2*(oscCost k*d)+4*d by ring]
    apply clipped_tails hc hd (mul_nonneg (osc_cost_nonneg k) hd.le) (osc_cont h t) (osc_unit t f)
    intro u w huw sub far
    apply ih huw (fun x hx => h x (sub hx)) (fun x hx => v x (sub hx) (far x hx))
    intro eq x hx z
    subst k
    have r := l x (sub hx)
    rw [show 1+1=2 from rfl,z,abs_zero,mul_zero] at r
    norm_num at r

theorem osc_interval {k : ℕ} (hk : 2≤k) {a b d t : ℝ} {f : ℝ → ℝ}
    (hab : a≤b) (hd : 0<d) (ht : 0<t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤t*d^k*|lineD k f x|) :
    ‖∫ x in a..b, osc t f x‖≤oscCost k*d :=
  osc_induction (by omega) hab hd ht h l (by omega)

end Dispersion

end
end SlabHeat3D
