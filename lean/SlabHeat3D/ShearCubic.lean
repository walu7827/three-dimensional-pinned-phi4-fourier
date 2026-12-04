import SlabHeat3D.NormalLevel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def axesPair (e n : Direction) : Prop := (e=ey ∧ n=ex) ∨ (e=ex ∧ n=ey)

def cubicForm (n d : Direction) : ℝ :=
  n.1*(d.1^2-d.2^2)-2*n.2*d.1*d.2

theorem reference_tensor {f : PlanePoint → ℝ} {p : PlanePoint} {s : ℝ}
    (h : CubicAt f p s⁻¹) (hs : 0<s) (n d : Direction) :
    s*tensor3 f p (axis n) (axis d) (axis d)=cubicForm n d := by
  have a := h.dxx n
  have b := h.dxy n
  have c := h.dyy n
  rw [dir_third h.smooth] at a b c
  rw [axis_expansion d]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,a,b,c,tensor_swap_inner h.smooth (axis n) ay ax]
  unfold cubicForm
  field_simp
  ring

theorem shear_cubic_gap {e n : Direction} (h : axesPair e n) (p : ℝ) :
    let d := e+p • n
    1/8≤|cubicForm d d| ∨ 1/8≤|cubicForm n d| := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [cubicForm,ex,ey] <;> by_contra! k
  · obtain ⟨a,b⟩ := k
    have u := abs_lt.mp b
    have v := abs_lt.mp a
    rcases le_total 0 p with l|l
    · have g : 1/2≤p := by nlinarith only [u.1,l]
      nlinarith only [v.1,g,mul_le_mul_of_nonneg_left u.2.le l]
    · have g : p≤ -(1/2) := by nlinarith only [u.1,l]
      nlinarith only [v.2,g,mul_le_mul_of_nonpos_left u.2.le l]
  · obtain ⟨a,b⟩ := k
    have v := abs_lt.mp a
    nlinarith only [v.2,b,abs_nonneg p,sq_abs p]

theorem corrected_gap {C M Q H : ℝ} (hh : H≠0) (hu : |H|≤3) (hq : |Q|≤1/1024)
    (hm : 1/16≤|C| ∨ 1/16≤|M|) :
    1/16≤|C| ∨ 1/512≤|Q-3*M^2/H| := by
  rcases hm with h|h
  · exact Or.inl h
  right
  have m : 1/256≤M^2 := by nlinarith only [h,sq_abs M]
  have l : 1/256≤|3*M^2/H| := by
    rw [abs_div,abs_of_nonneg (by positivity : 0≤3*M^2),le_div_iff₀ (abs_pos.mpr hh)]
    linarith only [m,hu]
  have a := abs_sub_le (3*M^2/H) Q 0
  rw [sub_zero,sub_zero,abs_sub_comm (3*M^2/H)] at a
  linarith only [a,hq,l]

end Dispersion

end
end SlabHeat3D
