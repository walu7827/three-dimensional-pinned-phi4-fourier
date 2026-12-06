import SlabHeat3D.BoxNormal
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

theorem model_axis {q : ℝ} (hq : |q|=1/4) {y : Direction} (hy : ‖y‖≤2) :
    ∃ e n : Direction, ∃ a : ℝ, axesPair e n ∧ 1/4≤|a| ∧ |a|≤9/4 ∧
      ∀ (H : Direction →L[ℝ] Direction →L[ℝ] ℝ) (s ε : ℝ) (z : Direction),
        ‖z-y‖≤ε →
        |s*H ex ex-(q+z.1)|≤ε → |s*H ey ey-(q-z.1)|≤ε →
        |s*H ex ey+z.2|≤ε → |s*H ey ex+z.2|≤ε →
        |a-s*H n n|≤2*ε ∧ |-y.2-s*H e n|≤2*ε := by
  have x := abs_le.mp ((norm_fst_le y).trans hy)
  have u := abs_le.mp hq.le
  have v : 1/4≤|q+y.1| ∨ 1/4≤|q-y.1| := by
    by_contra! h
    rcases (abs_eq (by norm_num : (0:ℝ)≤1/4)).mp hq with k|k <;>
      linarith only [k,abs_lt.mp h.1,abs_lt.mp h.2]
  have k {z : Direction} {ε : ℝ} (hz : ‖z-y‖≤ε) :
      |z.1-y.1|≤ε ∧ |z.2-y.2|≤ε :=
    ⟨(norm_fst_le _).trans hz,(norm_snd_le _).trans hz⟩
  rcases v with g|g
  · refine ⟨ey,ex,q+y.1,Or.inl ⟨rfl,rfl⟩,g,abs_le.mpr (by constructor <;> linarith),?_⟩
    intro H s ε z hz a _ _ d
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [abs_le.mp a,abs_le.mp d,abs_le.mp (k hz).1,abs_le.mp (k hz).2]
  · refine ⟨ex,ey,q-y.1,Or.inr ⟨rfl,rfl⟩,g,abs_le.mpr (by constructor <;> linarith),?_⟩
    intro H s ε z hz _ b c _
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [abs_le.mp b,abs_le.mp c,abs_le.mp (k hz).1,abs_le.mp (k hz).2]

end Dispersion

end
end SlabHeat3D
