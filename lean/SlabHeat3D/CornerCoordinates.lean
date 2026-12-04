import SlabHeat3D.StationaryCurves
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- Flip each coordinate by its sine at the corner. -/
def flipAt (z u : RealTriple) : RealTriple :=
  (Real.sin z.1*u.1,Real.sin z.2.1*u.2.1,Real.sin z.2.2*u.2.2)

def tangent (z : RealTriple) (x y : ℝ) :=
  flipAt z (x+Real.sqrt 3*y,x-Real.sqrt 3*y,-2*x)

def harmonicCubic (x y : ℝ) := x^3-3*x*y^2

theorem flip_twice {z : RealTriple} (h : Corner z) (u : RealTriple) :
    flipAt z (flipAt z u)=u := by
  have e (a b : ℝ) (ha : Real.cos a=0) : Real.sin a*(Real.sin a*b)=b := by
    rw [← mul_assoc,← pow_two,sin_unit ha,one_mul]
  simp only [flipAt,e _ _ h.1,e _ _ h.2.1,e _ _ h.2.2]

theorem tangent_kernel {z : RealTriple} (h : Corner z) (x y : ℝ) :
    dot3 (sine z) (tangent z x y)=0 := by
  have e := flip_twice h (x+Real.sqrt 3*y,x-Real.sqrt 3*y,-2*x)
  change (flipAt z (flipAt z _)).1 + (flipAt z (flipAt z _)).2.1 +
    (flipAt z (flipAt z _)).2.2 = 0
  rw [e]
  ring

theorem tangent_coordinates {z : RealTriple} (h : Corner z) (u : RealTriple) :
    dot3 (sine z) u=0 ↔ ∃! p : ℝ × ℝ, tangent z p.1 p.2=u := by
  have hp : 0<Real.sqrt 3 := by positivity
  constructor
  · intro hu
    let d := flipAt z u
    change d.1+d.2.1+d.2.2=0 at hu
    let x := -d.2.2/2
    let y := (d.1-d.2.1)/(2*Real.sqrt 3)
    have hy : Real.sqrt 3*y=(d.1-d.2.1)/2 := by
      unfold y
      field_simp
    have he : (x+Real.sqrt 3*y,x-Real.sqrt 3*y,-2*x)=d := by
      rw [hy]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      all_goals dsimp only [x]; linarith only [hu]
    refine ⟨(x,y),?_,?_⟩
    · exact (congrArg (flipAt z) he).trans (flip_twice h u)
    · rintro ⟨a,b⟩ eq
      have k : (a+Real.sqrt 3*b,a-Real.sqrt 3*b,-2*a)=d :=
        (flip_twice h _).symm.trans (congrArg (flipAt z) eq)
      rw [←he] at k
      simp only [Prod.mk.injEq] at k
      refine Prod.ext ?_ ?_
      · exact show a=x by linarith only [k.2.2]
      · change b=y
        apply mul_left_cancel₀ hp.ne'
        linarith only [k.1,k.2.1]
  · rintro ⟨p,rfl,_⟩
    exact tangent_kernel h _ _

theorem tangent_size {z : RealTriple} (h : Corner z) (x y : ℝ) :
    dot3 (tangent z x y) (tangent z x y)=6*(x^2+y^2) := by
  have e (a b : ℝ) (ha : Real.cos a=0) : Real.sin a*b*(Real.sin a*b)=b^2 := by
    rw [← pow_two,mul_pow,sin_unit ha,one_mul]
  simp only [dot3,tangent,flipAt,e _ _ h.1,e _ _ h.2.1,e _ _ h.2.2]
  linear_combination 2*y^2*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem tangent_cubic {z : RealTriple} (h : Corner z) (x y : ℝ) :
    cubic z (tangent z x y)=6*harmonicCubic x y := by
  have e (a b : ℝ) (ha : Real.cos a=0) : Real.sin a*(Real.sin a*b)^3=b^3 := by
    calc
      _ = (Real.sin a ^ 2)^2*b^3 := by ring
      _ = _ := by rw [sin_unit ha]; ring
  simp only [cubic,tangent,flipAt,e _ _ h.1,e _ _ h.2.1,e _ _ h.2.2,harmonicCubic]
  linear_combination -6*x*y^2*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem corner_normal_jet {m r : ℝ} (hm : 0<m) {z u a : ℝ → RealTriple}
    (hz : ∀ᶠ s in 𝓝 r, Along z (u s) s) (hu : ∀ᶠ s in 𝓝 r, Along u (a s) s)
    {b v : RealTriple} (ha : Along a b r) (hs : Stationary m v (z r))
    (hr : SmallRank m (z r)) {x y : ℝ} (ht : u r=tangent (z r) x y) :
    let f := fun s => phase m v (z s)
    deriv f r=0 ∧ deriv (deriv f) r=0 ∧
      HasDerivAt (deriv (deriv f)) (6*harmonicCubic x y/Real.sqrt (m+6)) r := by
  have h := (small_rank_iff hm _).mp hr
  have k := stationary_curve_jet hm hz hu ha hs h (ht.symm ▸ tangent_kernel h x y)
  have w : wave m (z r)=Real.sqrt (m+6) := by
    simp [wave,latticeEnergy,h.1,h.2.1,h.2.2]
  rw [ht,tangent_cubic h,w] at k
  exact k

end Dispersion

end
end SlabHeat3D
