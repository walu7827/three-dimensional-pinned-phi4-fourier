import SlabHeat3D.VanishingCosines
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def atZero (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f 0

def FlatFive (f : ℝ → ℝ) : Prop := ∀ n : ℕ, n≤5 → atZero f n=0

variable {f g w : ℝ → ℝ}

theorem FlatFive.congr (h : FlatFive f) (e : g =ᶠ[𝓝 0] f) : FlatFive g :=
  fun n hn => (e.iteratedDeriv_eq n).trans (h n hn)

theorem FlatFive.mul (h : FlatFive f) (hf : ContDiffAt ℝ ⊤ f 0) (hg : ContDiffAt ℝ ⊤ g 0) :
    FlatFive (fun t => f t*g t) := by
  intro n hn
  rw [atZero,iteratedDeriv_fun_mul (hf.of_le le_top) (hg.of_le le_top)]
  apply Finset.sum_eq_zero
  intro i hi
  have b : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show iteratedDeriv i f 0=0 from h i (b.trans hn),mul_zero,zero_mul]

theorem lineD_eq_iterated (n : ℕ) (f : ℝ → ℝ) : lineD n f=iteratedDeriv n f := by
  induction n with
  | zero => exact iteratedDeriv_zero.symm
  | succ n ih => rw [lineD,ih,iteratedDeriv_succ]

theorem energy_derivatives {x y z : ℝ → ℝ} (m : ℝ)
    (a : ContDiffAt ℝ ⊤ x 0) (b : ContDiffAt ℝ ⊤ y 0) (c : ContDiffAt ℝ ⊤ z 0) :
    EnergyJet (atZero x) (atZero y) (atZero z)
      (atZero (fun t => m+6-2*x t-2*y t-2*z t)) := by
  refine ⟨?_⟩
  intro n hn _
  have i := (contDiffAt_const (c := (2:ℝ))).mul (a.of_le (le_top : (n : WithTop ℕ∞)≤⊤))
  have j := (contDiffAt_const (c := (2:ℝ))).mul (b.of_le (le_top : (n : WithTop ℕ∞)≤⊤))
  have k := (contDiffAt_const (c := (2:ℝ))).mul (c.of_le (le_top : (n : WithTop ℕ∞)≤⊤))
  have d := (contDiffAt_const (c := m+6)).sub i
  unfold atZero
  rw [iteratedDeriv_fun_sub (d.sub j) k,iteratedDeriv_fun_sub d j,
    iteratedDeriv_fun_sub contDiffAt_const i,iteratedDeriv_const,
    if_neg (by omega : n≠0)]
  simp only [iteratedDeriv_const_mul_field]
  ring

theorem circle_derivatives {a : ℝ} (hf : ContDiffAt ℝ ⊤ f 0) (hw : ContDiffAt ℝ ⊤ w 0)
    (h : FlatFive (fun t => f t*f t+a*w t-1)) :
    CircleJet (atZero f) (atZero w) a := by
  have eq (n : ℕ) (hn : n≤5) :
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*atZero f i*atZero f (n-i))+
        a*atZero w n=(if n=0 then 1 else 0) := by
    have x := h n hn
    have b := hf.of_le (le_top : (n : WithTop ℕ∞)≤⊤)
    have c := (contDiffAt_const (c := a)).mul (hw.of_le (le_top : (n : WithTop ℕ∞)≤⊤))
    rw [atZero,iteratedDeriv_fun_sub ((b.mul b).add c) contDiffAt_const,
      iteratedDeriv_fun_add (b.mul b) c,iteratedDeriv_fun_mul b b,
      iteratedDeriv_const_mul_field,iteratedDeriv_const] at x
    exact sub_eq_zero.mp x
  constructor
  · have k := eq 0 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]
  · have k := eq 1 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]
  · have k := eq 2 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]
  · have k := eq 3 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]
  · have k := eq 4 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]
  · have k := eq 5 (by decide)
    norm_num [Finset.sum_range_succ,Nat.choose] at k
    linarith only [k]

end Dispersion

end
end SlabHeat3D
