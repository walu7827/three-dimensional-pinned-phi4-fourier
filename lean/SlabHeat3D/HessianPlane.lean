import SlabHeat3D.GradientRigidity
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

variable {m : ℝ} {z : RealTriple}

theorem second_symm (m : ℝ) (z x y : RealTriple) : second m z x y=second m z y x := by
  unfold second bend
  ring

theorem second_pair (m : ℝ) (z x y u : RealTriple) (a b : ℝ) :
    second m z (a • x+b • y) u=a*second m z x u+b*second m z y u := by
  simp only [second,bend,slope,dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem second_sum (m : ℝ) (z x y u : RealTriple) :
    second m z (x+y) u=second m z x u+second m z y u := by
  simpa using second_pair m z x y u 1 1

structure HessianPlane (m : ℝ) (z e d : RealTriple) : Prop where
  pivot : second m z e e≠0
  minor : second m z e e*second m z d d≠second m z e d*second m z d e

theorem hessian_plane (rank : ¬SmallRank m z) : ∃ e d, HessianPlane m z e d := by
  let H := second m z
  have sym (x y) : H x y=H y x := second_symm m z x y
  have add (x y u) : H (x+y) u=H x u+H y u := second_sum m z x y u
  have right (u x y) : H u (x+y)=H u x+H u y := by
    rw [sym,add,sym x u,sym y u]
  have quad (x y) : H (x+y) (x+y)=H x x+2*H x y+H y y := by
    rw [add,right,right,sym y x]
    ring
  have pivot : ∃ e, H e e≠0 := by
    by_contra! k
    have zero (x y) : H x y=0 := by linarith only [quad x y,k (x+y),k x,k y]
    exact rank (fun u d a b => by change H u a*H d b=H u b*H d a; simp only [zero,mul_zero])
  obtain ⟨e,p⟩ := pivot
  by_contra k
  have diagonal (x) : H e e*H x x=H e x*H e x := by
    by_contra ne
    exact k ⟨e,x,p,show H e e*H x x≠H e x*H x e by rw [sym x e]; exact ne⟩
  have pair (x y) : H e e*H x y=H e x*H e y := by
    have t := diagonal (x+y)
    rw [quad,right] at t
    linarith only [t,diagonal x,diagonal y]
  apply rank
  intro u d a b
  apply mul_left_cancel₀ (pow_ne_zero 2 p)
  change H e e^2*(H u a*H d b)=H e e^2*(H u b*H d a)
  calc
    _ = (H e e*H u a)*(H e e*H d b) := by ring
    _ = (H e e*H u b)*(H e e*H d a) := by rw [pair,pair,pair,pair]; ring
    _ = _ := by ring

theorem HessianPlane.kernel {e d : RealTriple} (h : HessianPlane m z e d) {a b : ℝ}
    (x : second m z (a • e+b • d) e=0) (y : second m z (a • e+b • d) d=0) :
    a=0 ∧ b=0 := by
  rw [second_pair] at x y
  have nz := sub_ne_zero.mpr h.minor
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination second m z d d*x-second m z d e*y
  · apply mul_left_cancel₀ nz
    linear_combination second m z e e*y-second m z e d*x

end Dispersion

end
end SlabHeat3D
