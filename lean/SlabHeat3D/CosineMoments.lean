import SlabHeat3D.CircleJet
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- A cubic annihilates the three ratios after weighting by one power.
A zero ratio can use any nonzero root. Equal ratios need no grouping. -/
theorem cosine_moments {x y z r s t : ℝ}
    (b : x*r^2+y*s^2+z*t^2=0) (c : x*r^3+y*s^3+z*t^3=0)
    (d : x*r^4+y*s^4+z*t^4=0) : x*r+y*s+z*t=0 := by
  have root (u : ℝ) : ∃ v : ℝ, v≠0 ∧ u*(u-v)=0 := by
    by_cases k : u=0
    · exact ⟨1,one_ne_zero,by simp [k]⟩
    · exact ⟨u,k,by ring⟩
  obtain ⟨i,hi,a₁⟩ := root r
  obtain ⟨j,hj,a₂⟩ := root s
  obtain ⟨k,hk,a₃⟩ := root t
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hi hj) hk)
  linear_combination d-(i+j+k)*c+(i*j+i*k+j*k)*b-
    x*(r-j)*(r-k)*a₁-y*(s-i)*(s-k)*a₂-z*(t-i)*(t-j)*a₃

set_option maxHeartbeats 800000 in
theorem regular_energy {x y z w : ℕ → ℝ} {a b c : ℝ}
    (e : EnergyJet x y z w) (X : CircleJet x w a) (Y : CircleJet y w b)
    (Z : CircleJet z w c) (hx : x 0≠0) (hy : y 0≠0) (hz : z 0≠0) : w 1=0 := by
  let r := a/x 0^2
  let s := b/y 0^2
  let t := c/z 0^2
  obtain ⟨x₁,x₂,x₃,x₄⟩ := X.regular hx (r := r) (by unfold r; field_simp)
  obtain ⟨y₁,y₂,y₃,y₄⟩ := Y.regular hy (r := s) (by unfold s; field_simp)
  obtain ⟨z₁,z₂,z₃,z₄⟩ := Z.regular hz (r := t) (by unfold t; field_simp)
  by_contra h
  have m₁ : x 0*r+y 0*s+z 0*t=1 := by
    apply mul_left_cancel₀ h
    linear_combination x₁+y₁+z₁-e.eq 1 (by decide) (by decide)
  have m₂ : x 0*r^2+y 0*s^2+z 0*t^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination x₂+y₂+z₂-2*e.eq 2 (by decide) (by decide)-2*w 2*m₁
  have m₃ : x 0*r^3+y 0*s^3+z 0*t^3=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h)
    linear_combination (x₃+y₃+z₃-4*e.eq 3 (by decide) (by decide)-4*w 3*m₁-
      6*w 1*w 2*m₂)/3
  have m₄ : x 0*r^4+y 0*s^4+z 0*t^4=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 h)
    linear_combination (x₄+y₄+z₄-8*e.eq 4 (by decide) (by decide)-8*w 4*m₁-
      4*(4*w 1*w 3+3*w 2^2)*m₂-36*w 1^2*w 2*m₃)/15
  exact zero_ne_one ((cosine_moments m₂ m₃ m₄).symm.trans m₁)

end Dispersion

end
end SlabHeat3D
