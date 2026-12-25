import Mathlib

/-!
# M4: regrouping the test residual by the grades of the test

technical.tex, end of the proof of (weak): `⟨x,(∂_r+𝒦)Z_pol⟩` with `Z_pol=∑_{i≤N}O_{j_i}Z_i`. Level `i`
meets the test grades `j_i-2`, `j_i`, `j_i+2` (`pair_polar_three`): a descent `L_i`, a diagonal term
`D_i` and a rise `U_i`. Grouped by the test grade, grade `j_k` receives `D_k+L_{k+1}+U_{k-1}`; the grade
below the lowest level receives the first descent `L_0`, and the grade above the highest level the
last rise `U_N` (`regroup_levels`).
-/

namespace SlabHeat3D.FiniteMin
open Finset

/-- **Regrouping by test grade.** -/
theorem regroup_levels (L D U : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1),(L i+D i+U i)=
      L 0+U N+∑ k ∈ range (N+1),(D k+(if k<N then L (k+1) else 0)+(if 0<k then U (k-1) else 0)) := by
  have hL : ∑ k ∈ range (N+1),(if k<N then L (k+1) else 0)=∑ k ∈ range N,L (k+1) := by
    rw [sum_range_succ,if_neg (lt_irrefl N),add_zero]
    exact sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
  have hU : ∑ k ∈ range (N+1),(if 0<k then U (k-1) else 0)=∑ k ∈ range N,U k := by
    rw [sum_range_succ',if_neg (lt_irrefl 0),add_zero]
    exact sum_congr rfl fun k _ => by rw [if_pos (Nat.succ_pos k),Nat.add_sub_cancel]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib (s:=range (N+1)) (f:=fun k => D k+_),
    sum_add_distrib (s:=range (N+1)) (f:=D),hL,hU,sum_range_succ' L,sum_range_succ U]
  ring

end SlabHeat3D.FiniteMin
