import SlabHeat3D.NormalSquare
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- At transverse displacement zero the full derivative fixes all four
parameters and rescales the displacement by a strictly positive factor. -/
theorem normal_map_regular {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    ContDiffAt ℝ ⊤ (normalMap a) (p,0) ∧
    ∃ L : ChartPoint ≃L[ℝ] ChartPoint,
      HasFDerivAt (normalMap a) L.toContinuousLinearMap (p,0) ∧
      ∀ d, L d=(d.1,d.2*Real.sqrt (weight a (p,0))) := by
  have hp := (weight_center ha h).2
  have hw := (weight_smooth h ⊤).sqrt hp.ne'
  refine ⟨contDiffAt_fst.prodMk (contDiffAt_snd.mul hw),?_⟩
  let b := Units.mk0 (Real.sqrt (weight a (p,0))) (Real.sqrt_pos.2 hp).ne'
  let L := (ContinuousLinearEquiv.refl ℝ Params).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ b)
  refine ⟨L,?_,fun _ => rfl⟩
  have hw' := (hw.differentiableAt (by simp)).hasFDerivAt
  have d := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hw')
  apply d.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  refine Prod.ext rfl ?_
  · change (0:ℝ)*(fderiv ℝ (fun y => Real.sqrt (weight a y)) (p,0) x)+Real.sqrt (weight a (p,0))*x.2=x.2*Real.sqrt (weight a (p,0))
    ring

/-- A joint local inverse, including the mass and speed as parameters.
In inverse coordinates the dependence on the last variable is exactly
minus its square. Both sides use the same free angles. -/
theorem normal_inverse_split {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    ∃ inv : ChartPoint → ChartPoint,
      ContDiffAt ℝ ⊤ inv (p,0) ∧ inv (p,0)=(p,0) ∧
      (∀ᶠ q in 𝓝 ((p,0) : ChartPoint), inv (normalMap a q)=q) ∧
      ∀ᶠ q in 𝓝 ((p,0) : ChartPoint), normalMap a (inv q)=q ∧ (inv q).1=q.1 ∧
        ∀ v : RealTriple, v.1=q.1.2.1 →
          phase q.1.1 v (shifted a (inv q))=phase q.1.1 v (graph a q.1)-q.2^2 := by
  obtain ⟨hd,L,d,_⟩ := normal_map_regular ha h
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have fix : normalMap a (p,0)=(p,0) := by simp [normalMap]
  let inv := hd.localInverse d nz
  have smooth : ContDiffAt ℝ ⊤ inv (p,0) := fix ▸ hd.to_localInverse d nz
  have center : inv (p,0)=(p,0) := (congrArg inv fix).symm.trans (hd.localInverse_apply_image d nz)
  have strict := hd.hasStrictFDerivAt' d nz
  have right : ∀ᶠ q in 𝓝 (normalMap a (p,0)), normalMap a (inv q)=q :=
    strict.eventually_right_inverse
  rw [fix] at right
  have t : Tendsto inv (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa only [center] using (show Tendsto inv (𝓝 (p,0)) (𝓝 (inv (p,0))) from smooth.continuousAt)
  refine ⟨inv,smooth,center,strict.eventually_left_inverse,?_⟩
  filter_upwards [right,t.eventually (split_near ha h)] with q eq split
  have param : (inv q).1=q.1 := by
    exact (congrArg Prod.fst eq : (normalMap a (inv q)).1=q.1)
  refine ⟨eq,param,?_⟩
  intro v hv
  specialize split v (by rw [param,hv])
  rwa [param,eq] at split

theorem corner_split {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    let p := base m v z
    graph z.1 p=z ∧
    (∃ inv : ChartPoint → ChartPoint,
      ContDiffAt ℝ ⊤ inv (p,0) ∧ inv (p,0)=(p,0) ∧
      (∀ᶠ q in 𝓝 ((p,0) : ChartPoint), inv (normalMap z.1 q)=q) ∧
      ∀ᶠ q in 𝓝 ((p,0) : ChartPoint), normalMap z.1 (inv q)=q ∧ (inv q).1=q.1 ∧
        ∀ w : RealTriple, w.1=q.1.2.1 →
          phase q.1.1 w (shifted z.1 (inv q))=phase q.1.1 w (graph z.1 q.1)-q.2^2) ∧
    ∀ x y : ℝ, let f := reducedRay m v z x y
               deriv f 0=0 ∧ deriv (deriv f) 0=0 ∧
                 HasDerivAt (deriv (deriv f)) (6*harmonicCubic x y/Real.sqrt (m+6)) 0 := by
  have hc := (small_rank_iff hm z).mp hr
  obtain ⟨h,e⟩ := normal_at_center hm hs hc
  exact ⟨e,normal_inverse_split hc.1 h,reduced_ray_jet hm hs hr⟩

end Dispersion

end
end SlabHeat3D
