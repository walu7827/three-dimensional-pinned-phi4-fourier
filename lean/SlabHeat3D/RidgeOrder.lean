import SlabHeat3D.CriticalGraph
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

variable {m : ℝ} {v z e d k : RealTriple} {g : LinePoint → Direction}

/-- Every fixed direction is a constant multiple of the derivative
of the reduced phase along this graph, because the other two
directional derivatives vanish identically there. -/
theorem CriticalGraph.gradient (h : CriticalGraph (m,v) z e d k g) (hm : 0<m)
    (r : RealTriple) :
    (fun s => first m v (ridgeAngle z e d k g ((m,v),s)) (planeFrame e d k r))
      =ᶠ[𝓝 0] fun s => r.1*deriv (fun t => ridgePhase z e d k g ((m,v),t)) s := by
  have i : ContinuousAt (fun s : ℝ => ((m,v),s)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [i.tendsto.eventually (h.smooth.eventually (by simp)),
    i.tendsto.eventually h.critical] with t sm c
  have a := ridge_derivative (z := z) (e := e) (d := d) (k := k) (b := (m,v)) sm
  have b := (phase_along hm (along_of_derivative a) v).deriv
  change first m v (ridgeAngle z e d k g ((m,v),t)) e=0 ∧
    first m v (ridgeAngle z e d k g ((m,v),t)) d=0 at c
  dsimp only [ridgePhase]
  rw [b,first_frame,first_frame,c.1,c.2]
  ring

theorem CriticalGraph.tangent_ne (h : CriticalGraph (m,v) z e d k g)
    (frame : RegularFrame m z e d k) :
    deriv (fun s => ridgeAngle z e d k g ((m,v),s)) 0≠0 := by
  rw [(ridge_derivative h.smooth).deriv]
  intro eq
  have a := frame.bij.1 (eq.trans (map_zero (planeFrame e d k)).symm)
  exact one_ne_zero (congrArg Prod.fst a : (1:ℝ)=0)

/-- The reduced phase is the actual phase restricted to the
local critical branch supplied by the stationary equations. -/
theorem ridge_order (hm : 0<m) (hv : Stationary m v z) (rank : ¬SmallRank m z)
    (frame : RegularFrame m z e d k) (h : CriticalGraph (m,v) z e d k g) :
    ∃ n : ℕ, 2≤n ∧ n≤6 ∧ lineD n (fun s => ridgePhase z e d k g ((m,v),s)) 0≠0 := by
  by_contra! zero
  let y := fun s => ridgeAngle z e d k g ((m,v),s)
  have sm : ContDiffAt ℝ ⊤ y 0 :=
    h.angles.comp (f := fun s => ((m,v),s)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have center : y 0=z := h.center
  apply h.tangent_ne frame
  apply gradient_rigidity (v := v) hm sm (by rwa [center])
  intro u n hn
  by_cases j : n=0
  · subst n
    rw [atZero,iteratedDeriv_zero,center,hv u]
  obtain ⟨r,rfl⟩ := frame.bij.2 u
  have b := zero (n+1) (by omega) (by omega)
  rw [lineD_eq_iterated,iteratedDeriv_succ'] at b
  rw [atZero,(h.gradient hm r).iteratedDeriv_eq n,iteratedDeriv_const_mul_field,b,mul_zero]

end Dispersion

end
end SlabHeat3D
