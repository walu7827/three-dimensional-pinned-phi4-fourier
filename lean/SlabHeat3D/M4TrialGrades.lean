import SlabHeat3D.M4GradeLoc

/-!
# M4: the trial regrouped by test grades

technical.tex, "To return to the microscopic equation": the level readings `levelRd_i` of
`trial_slab` are the same-degree part `s_i` (read at the grade of level `i`) plus the descent
`d_i` (read one grade lower). Regrouped by the test grade, the descent of level `0` meets the
quadratic part of `D_F`, the grade of level `i<m` collects `s_i+d_{i+1}` (`grade_same`,
`grade_desc`, `grade_combine`), and the top level keeps `s_m` with the last rise
(`levelRd_split`, `grades_sum`).
-/

namespace SlabHeat3D
open Finset

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **Regrouping by test grade**: `∑_{i≤m}(s_i+d_i)=d_0+∑_{i<m}(s_i+d_{i+1})+s_m`, and a bound
`|s_i+d_{i+1}-g_i|≤e_i` on every grade below the top gives the sum up to `∑e_i`. -/
theorem grades_sum (s d g e : ℕ → ℝ) (m : ℕ) (h : ∀ i < m,|s i+d (i+1)-g i| ≤ e i) :
    |∑ i ∈ range (m+1),(s i+d i)-(d 0+∑ i ∈ range m,g i+s m)| ≤ ∑ i ∈ range m,e i := by
  have reg : ∀ m : ℕ,∑ i ∈ range (m+1),(s i+d i)=d 0+∑ i ∈ range m,(s i+d (i+1))+s m := by
    intro m
    induction m with
    | zero => simp; ring
    | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring
  rw [reg,show d 0+∑ i ∈ range m,(s i+d (i+1))+s m-(d 0+∑ i ∈ range m,g i+s m)=
      ∑ i ∈ range m,(s i+d (i+1)-g i) by rw [sum_sub_distrib]; ring]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_range.1 hi))

/-- **A level reading is its same-degree part plus its descent.** -/
theorem levelRd_split {ε : ℝ} (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1)) (A : Matrix I I ℝ)
    (Z Y : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i)) (hY : ∀ i,SlotSymmetric (Y i))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    levelRd (ε:=ε) Eg Qg A Z Y hZ hY h i=
      (((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (symC (Y i) (hY i))).val t).re-
        (n:ℝ)*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC (Z i) (hZ i)))).val t).re))+
      ((n:ℝ)*ε)*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise A (h i) t*((Eg (i+1) (symC (Z i) (hZ i))).val t).re) := by
  unfold levelRd; ring

end SlabHeat3D
