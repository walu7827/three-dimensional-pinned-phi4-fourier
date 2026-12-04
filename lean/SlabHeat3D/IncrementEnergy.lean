import SlabHeat3D.HeatFluctuation
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : ℝ≥0 → E} {D : ℝ}
variable (h : ∀ a b : ℝ≥0, a≤b → ‖F b-F a‖^2=D*((b:ℝ)-a))
include h

theorem separated_increments {a b c d : ℝ≥0} (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    ⟪F b-F a,F d-F c⟫_ℝ=0 := by
  have i := h a c (hab.trans hbc)
  have j := h a d (hab.trans (hbc.trans hcd))
  have k := h b c hbc
  have l := h b d (hbc.trans hcd)
  simp only [norm_sub_sq_real] at i j k l
  rw [real_inner_comm,inner_sub_left,inner_sub_right,inner_sub_right]
  linarith

theorem grid_energy (u : ℕ → ℝ≥0) (hu : Monotone u) (w : ℕ → ℝ) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, w i • (F (u (i+1))-F (u i))‖^2=
      D*∑ i ∈ Finset.range N, w i^2*((u (i+1):ℝ)-u i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,norm_add_sq_real,ih,sum_inner]
    have e (i : ℕ) (hi : i∈Finset.range n) :
        ⟪w i • (F (u (i+1))-F (u i)),w n • (F (u (n+1))-F (u n))⟫_ℝ=0 := by
      rw [real_inner_smul_left,real_inner_smul_right,separated_increments h
        (hu (Nat.le_succ i)) (hu (Finset.mem_range.mp hi)) (hu (Nat.le_succ n)),mul_zero,mul_zero]
    rw [Finset.sum_eq_zero e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h _ _ (hu (Nat.le_succ n))]
    ring

theorem grid_dual (u : ℕ → ℝ≥0) (hu : Monotone u) (w : ℕ → ℝ) (N : ℕ) (f : E) :
    2*(∑ i ∈ Finset.range N, w i*(⟪F (u (i+1)),f⟫_ℝ-⟪F (u i),f⟫_ℝ)) ≤
      ‖f‖^2+D*∑ i ∈ Finset.range N, w i^2*((u (i+1):ℝ)-u i) := by
  have a := sq_nonneg ‖(∑ i ∈ Finset.range N, w i • (F (u (i+1))-F (u i)))-f‖
  rw [norm_sub_sq_real,grid_energy h u hu,sum_inner] at a
  simp only [real_inner_smul_left,inner_sub_left] at a
  linarith


end
end SlabHeat3D
