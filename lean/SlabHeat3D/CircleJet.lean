import SlabHeat3D.CornerReduction
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- Ordinary derivatives at zero, with no factorials absorbed.
The scalar a is the square of a velocity component. -/
structure CircleJet (c w : ℕ → ℝ) (a : ℝ) : Prop where
  base : c 0 ^ 2+a*w 0=1
  one : 2*c 0*c 1+a*w 1=0
  two : 2*c 0*c 2+2*c 1^2+a*w 2=0
  three : 2*c 0*c 3+6*c 1*c 2+a*w 3=0
  four : 2*c 0*c 4+8*c 1*c 3+6*c 2^2+a*w 4=0
  five : 2*c 0*c 5+10*c 1*c 4+20*c 2*c 3+a*w 5=0

structure EnergyJet (x y z w : ℕ → ℝ) : Prop where
  eq : ∀ n : ℕ, 1≤n → n≤4 → w n+2*(x n+y n+z n)=0

variable {x y z w : ℕ → ℝ} {a b d : ℝ}

theorem EnergyJet.swap (h : EnergyJet x y z w) : EnergyJet y x z w :=
  ⟨fun n l r => by linarith only [h.eq n l r]⟩

theorem EnergyJet.rotate (h : EnergyJet x y z w) : EnergyJet y z x w :=
  ⟨fun n l r => by linarith only [h.eq n l r]⟩

theorem CircleJet.zero_slope (h : CircleJet x w a) (p : x 0≠0) (k : w 1=0) : x 1=0 := by
  apply mul_left_cancel₀ p
  have b := h.one
  rw [k] at b
  linarith only [b]

theorem CircleJet.zero_center (h : CircleJet x w a) (p : x 0=0) : a*w 0=1 ∧ w 1=0 := by
  have c : a*w 0=1 := by simpa [p] using h.base
  have nz : a≠0 := left_ne_zero_of_mul_eq_one c
  exact ⟨c,(mul_eq_zero.mp (by simpa [p] using h.one : a*w 1=0)).resolve_left nz⟩

/-- Derivatives of the signed cosine branch, expressed in powers of
r=a/c(0)^2. There is no division by a or by an energy derivative. -/
theorem CircleJet.regular (h : CircleJet x w a) (p : x 0≠0) {r : ℝ}
    (hr : a=r*x 0^2) :
    2*x 1= -x 0*r*w 1 ∧
    4*x 2= -x 0*(2*r*w 2+r^2*w 1^2) ∧
    8*x 3= -x 0*(4*r*w 3+6*r^2*w 1*w 2+3*r^3*w 1^3) ∧
    16*x 4= -x 0*(8*r*w 4+4*r^2*(4*w 1*w 3+3*w 2^2)+
      36*r^3*w 1^2*w 2+15*r^4*w 1^4) := by
  subst a
  have i : x 1= -x 0*r*w 1/2 := by
    apply mul_left_cancel₀ p
    linarith only [h.one]
  have j : x 2= -x 0*(2*r*w 2+r^2*w 1^2)/4 := by
    apply mul_left_cancel₀ p
    have q := h.two
    rw [i] at q
    linarith only [q]
  have k : x 3= -x 0*(4*r*w 3+6*r^2*w 1*w 2+3*r^3*w 1^3)/8 := by
    apply mul_left_cancel₀ p
    have q := h.three
    rw [i,j] at q
    linarith only [q]
  refine ⟨by linarith only [i],by linarith only [j],by linarith only [k],?_⟩
  apply mul_left_cancel₀ p
  have q := h.four
  rw [i,j,k] at q
  linarith only [q]

end Dispersion

end
end SlabHeat3D
