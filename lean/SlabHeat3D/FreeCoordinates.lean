import SlabHeat3D.PlanarIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- Two free angles, and their inverse signed coordinates. -/
def freeAngles (z : RealTriple) (d : Direction) : Direction :=
  (z.2.1+(tangent z d.1 d.2).2.1,z.2.2+(tangent z d.1 d.2).2.2)

def freeInverse (z : RealTriple) (y : Direction) : Direction :=
  let x := -(Real.sin z.2.2*(y.2-z.2.2))/2
  (x,(x-Real.sin z.2.1*(y.1-z.2.1))/Real.sqrt 3)

theorem free_coordinates {z : RealTriple} (h : Corner z) :
    Function.LeftInverse (freeInverse z) (freeAngles z) ∧
    Function.RightInverse (freeInverse z) (freeAngles z) := by
  have a := sin_unit h.2.1
  have b := sin_unit h.2.2
  have k : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · intro d
    simp only [freeInverse,freeAngles,tangent,flipAt,add_sub_cancel_left]
    refine Prod.ext ?_ ?_
    · dsimp only
      linear_combination d.1*b
    · dsimp only
      apply (div_eq_iff k).mpr
      linear_combination d.1*b-(d.1-Real.sqrt 3*d.2)*a
  · intro y
    simp only [freeInverse,freeAngles,tangent,flipAt,mul_div_cancel₀ _ k]
    refine Prod.ext ?_ ?_
    · dsimp only
      field_simp
      linear_combination 2*(y.1-z.2.1)*a
    · dsimp only
      linear_combination (y.2-z.2.2)*b

theorem plane_args_free (z : RealTriple) (p : PlanePoint) :
    planeArgs z p=(p.1.1,p.1.2.1,freeAngles z p.2) := by
  simp [planeArgs,freePath,freeAngles]

abbrev LocalPoint := PlanePoint × ℝ
abbrev AngularPoint := Control × RealTriple

def packPoint (z : RealTriple) (l : LocalPoint) : ChartPoint := (planeArgs z l.1,l.2)

def rawPoint (z : RealTriple) (q : AngularPoint) : ChartPoint :=
  let p := base q.1.1 q.1.2 q.2
  (p,q.2.1-normalAngle z.1 p)

def toAngles (z : RealTriple) (inv : ChartPoint → ChartPoint) (l : LocalPoint) : AngularPoint :=
  (l.1.1,shifted z.1 (inv (packPoint z l)))

def fromAngles (z : RealTriple) (q : AngularPoint) : LocalPoint :=
  ((q.1,freeInverse z q.2.2),(normalMap z.1 (rawPoint z q)).2)

theorem pack_smooth (z : RealTriple) (l : LocalPoint) :
    ContDiffAt ℝ ⊤ (packPoint z) l := by
  unfold packPoint planeArgs freePath tangent flipAt
  fun_prop

theorem raw_center {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hc : Corner z) : rawPoint z ((m,v),z)=(base m v z,0) := by
  have e := (normal_at_center hm hs hc).2
  have g : normalAngle z.1 (base m v z)=z.1 := congrArg Prod.fst e
  simp only [rawPoint,g,sub_self]

theorem raw_smooth {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hc : Corner z) : ContDiffAt ℝ ⊤ (rawPoint z) ((m,v),z) := by
  let P := fun q : AngularPoint => base q.1.1 q.1.2 q.2
  have g : ContDiffAt ℝ ⊤ P ((m,v),z) := by unfold P base; fun_prop
  have h := (normal_smooth (normal_at_center hm hs hc).1 ⊤).comp (f := P) ((m,v),z) g
  exact g.prodMk ((contDiffAt_snd.fst).sub h)

theorem unpack_forward {z : RealTriple} (hc : Corner z) (inv : ChartPoint → ChartPoint)
    (l : LocalPoint) (e : normalMap z.1 (inv (packPoint z l))=packPoint z l) :
    fromAngles z (toAngles z inv l)=l := by
  let q := inv (packPoint z l)
  have p : q.1=planeArgs z l.1 := congrArg Prod.fst e
  have a : base l.1.1.1 l.1.1.2 (shifted z.1 q)=q.1 := by
    rw [show base l.1.1.1 l.1.1.2 (shifted z.1 q)=
      (l.1.1.1,l.1.1.2.1,q.1.2.2) from rfl,p,plane_args_free]
  have r : rawPoint z (toAngles z inv l)=q := by
    change (base l.1.1.1 l.1.1.2 (shifted z.1 q),
      normalAngle z.1 q.1+q.2-normalAngle z.1 (base l.1.1.1 l.1.1.2 (shifted z.1 q)))=q
    rw [a,add_sub_cancel_left]
  have t : (toAngles z inv l).2.2=freeAngles z l.1.2 := by
    change q.1.2.2=_
    rw [p,plane_args_free]
  rw [fromAngles,r,t,(free_coordinates hc).1 l.1.2]
  have k := congrArg Prod.snd e
  exact Prod.ext rfl k

theorem unpack_backward {z : RealTriple} (hc : Corner z) (inv : ChartPoint → ChartPoint)
    (q : AngularPoint) (e : inv (normalMap z.1 (rawPoint z q))=rawPoint z q) :
    toAngles z inv (fromAngles z q)=q := by
  have p : packPoint z (fromAngles z q)=normalMap z.1 (rawPoint z q) := by
    refine Prod.ext ?_ rfl
    change planeArgs z (q.1,freeInverse z q.2.2)=base q.1.1 q.1.2 q.2
    rw [plane_args_free]
    simp only [(free_coordinates hc).2 q.2.2,base]
  rw [toAngles,p,e]
  refine Prod.ext rfl ?_
  simp [shifted,rawPoint,base]

end Dispersion

end
end SlabHeat3D
