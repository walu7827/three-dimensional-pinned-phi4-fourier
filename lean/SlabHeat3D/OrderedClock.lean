import SlabHeat3D.ClockShear
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

/-- From (x,y,d,e,h) to (u,r₁,r₂,r₁',r₂'). -/
def fromLag (p : FiveTimes) : FiveTimes :=
  let x := p.1
  let y := p.2.1
  let d := p.2.2.1
  let e := p.2.2.2.1
  let h := p.2.2.2.2
  let r := e+max d 0
  let s := e+max (-d) 0
  (e+spanTime x y d+h,r,r+(y-d),s,s+(d-x))

theorem clock_preserving : MeasurePreserving fromLag := by
  let f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1+max p.2.1 0
  let g := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1+max (-p.2.1) 0
  let k := fun p : ℝ × ℝ × ℝ × ℝ => max (-p.2.2.1) 0
  let m := fun p : ℝ × ℝ × ℝ × ℝ => max p.2.1 p.2.2.2
  have a := clock_swap.comp (clock_reflect f (by unfold f; fun_prop))
  have b := clock_fourth.comp ((clock_shift g (by unfold g; fun_prop)).comp a)
  have c := clock_fourth.comp ((clock_shift k (by unfold k; fun_prop)).comp b)
  have d := clock_last.comp ((clock_shift Prod.fst measurable_fst).comp c)
  have h := (clock_shift m (by unfold m; fun_prop)).comp d
  convert h using 1
  funext ⟨x,y,t,e,u⟩
  simp only [Function.comp_apply,fromLag,f,g,k,m,spanTime]
  have r : max (-t) 0+t=max t 0 := by
    rcases le_total 0 t with a|a
    · rw [max_eq_right (by linarith : -t≤0),max_eq_left a]; ring
    · rw [max_eq_left (by linarith : 0≤ -t),max_eq_right a]; ring
  have i : e+max t 0=max (-t) 0+e+t := by linarith
  have j : e+max t 0+(y-t)=e+max (-t) 0+y := by linarith
  have l : e+max (-t) 0+(t-x)=e+max t 0-x := by linarith
  have v : e+max (max t 0+(y-t)) (max (-t) 0+(t-x)) =
      max (e+max (-t) 0+y) (e+max t 0-x) := by
    rw [add_max,←add_assoc,←add_assoc,j,l]
  rw [v,j,l,i,add_comm e (max (-t) 0)]


end
end SlabHeat3D
