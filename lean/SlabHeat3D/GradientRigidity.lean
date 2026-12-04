import SlabHeat3D.ApproximateCircle
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

theorem energy_smooth (m : ℝ) : ContDiff ℝ ⊤ (latticeEnergy m) := by
  unfold latticeEnergy
  fun_prop

theorem frequency_smooth {m : ℝ} (hm : 0<m) (z : RealTriple) :
    ContDiffAt ℝ ⊤ (wave m) z :=
  (energy_smooth m).contDiffAt.sqrt (lattice_energy_pos hm z).ne'

theorem along_of_derivative {z : ℝ → RealTriple} {t : ℝ} {d : RealTriple}
    (h : HasDerivAt z d t) : Along z d t := by
  have k := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t h
  have a := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t h
  have b := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t k
  have c := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t k
  exact ⟨a,b,c⟩

/-- If every directional derivative of the actual phase vanishes
through order five along the curve, the curve has zero tangent unless
the center is a rank-one corner. -/
theorem gradient_rigidity {m : ℝ} (hm : 0<m) {v : RealTriple} {z : ℝ → RealTriple}
    (sm : ContDiffAt ℝ ⊤ z 0) (rank : ¬SmallRank m (z 0))
    (flat : ∀ e, FlatFive (fun t => first m v (z t) e)) : deriv z 0=0 := by
  let E := fun t => latticeEnergy m (z t)
  let W := fun t => wave m (z t)
  let x := fun t => (z t).1
  let y := fun t => (z t).2.1
  let u := fun t => (z t).2.2
  have es : ContDiffAt ℝ ⊤ E 0 := (energy_smooth m).contDiffAt.comp 0 sm
  have ws : ContDiffAt ℝ ⊤ W 0 := (frequency_smooth hm _).comp 0 sm
  have p (t) : W t≠0 := (wave_pos hm _).ne'
  have sq (t) : W t^2=E t := wave_sq hm _
  have i : FlatFive (componentError x W v.1) := by
    simpa [componentError,x,W,first,slope,sine,dot3] using flat (1,0,0)
  have j : FlatFive (componentError y W v.2.1) := by
    simpa [componentError,y,W,first,slope,sine,dot3] using flat (0,1,0)
  have k : FlatFive (componentError u W v.2.2) := by
    simpa [componentError,u,W,first,slope,sine,dot3] using flat (0,0,1)
  have nz : ¬Corner (z 0) := fun h => rank ((small_rank_iff hm _).mpr h)
  obtain ⟨e,a,b,c⟩ := energy_rigidity
    (energy_derivatives m sm.fst.cos sm.snd.fst.cos sm.snd.snd.cos)
    (component_circle sm.fst ws es p sq i)
    (component_circle sm.snd.fst ws es p sq j)
    (component_circle sm.snd.snd ws es p sq k)
    (by simpa only [atZero,iteratedDeriv_zero,Corner] using nz)
  have d := along_of_derivative (sm.differentiableAt (by simp)).hasDerivAt
  exact Prod.ext (d.1.deriv.symm.trans (component_tangent sm.fst ws (p 0) sq i e a))
    (Prod.ext (d.2.1.deriv.symm.trans (component_tangent sm.snd.fst ws (p 0) sq j e b))
      (d.2.2.deriv.symm.trans (component_tangent sm.snd.snd ws (p 0) sq k e c)))

end Dispersion

end
end SlabHeat3D
