import SlabHeat3D.SlabRead
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- The last diagonal has no successor. The first descent and last ascent
are kept even when the truncation consists of a single layer. -/
theorem adjacent_read_sum (n : ℝ) (m : ℕ) (s : ℂ) (a lo mid hi : ℕ → ℂ)
    (b : s+a 0=n • (lo 0+mid 0+hi 0))
    (h : ∀ i<m, n • hi i+a (i+1)=n • (lo (i+1)+mid (i+1)+hi (i+1))) :
    0=s-n • lo 0+(∑ i ∈ Finset.range m, (a i-n • mid i-n • lo (i+1)))+
      (a m-n • mid m)-n • hi m := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    rw [smul_add,smul_add] at b
    calc
      0=s+a 0-(n • lo 0+n • mid 0+n • hi 0) := (sub_eq_zero.mpr b).symm
      _=_ := by abel
  | succ m ih =>
    have t := h m (Nat.lt_succ_self _)
    rw [smul_add,smul_add] at t
    have e := sub_eq_zero.mpr t
    have u := ih (fun i l => h i (Nat.lt_succ_of_lt l))
    rw [Finset.sum_range_succ]
    exact (show (0:ℂ)=0+0 from (add_zero _).symm).trans
      ((congrArg₂ (·+·) u e.symm).trans (by abel))

open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable (hn : 0<n)
local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε

theorem slab_read_interior {B : ℝ} (hb : 0≤B) {f y : ℝ → H}
    (e : ∀ r ∈ Ioo 0 B, f r=y r) : Λ B f=Λ B y := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume B] with r hr
  rw [uIoc_of_le hb]
  intro h
  rw [e r ⟨h.1,lt_of_le_of_ne h.2 hr⟩]

end
end SlabHeat3D
