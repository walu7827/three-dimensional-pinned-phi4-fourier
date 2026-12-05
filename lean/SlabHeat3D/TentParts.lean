import SlabHeat3D.ReferenceWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped Interval

/-- The first integration by parts of R5 (37), on the surviving interval. -/
private theorem ramp_parts {x d : ℝ → ℂ} (h : ∀ s,HasDerivAt x (d s) s)
    (c : Continuous d) (z : x 0=0) (r : ℝ) :
    (∫ s in (0:ℝ)..r,((r-s:ℝ):ℂ)*d s)=∫ s in (0:ℝ)..r,x s := by
  have p (s : ℝ) : HasDerivAt (fun u => ((r-u:ℝ):ℂ)) (-1) s := by
    simpa using ((hasDerivAt_const s r).sub (hasDerivAt_id' s)).ofReal_comp
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => p s)
    (fun s _ => h s) (continuous_const.intervalIntegrable ..) (c.intervalIntegrable ..)]
  simp [z]

theorem fold_parts {x y d e : ℝ → ℂ} (hx : ∀ s,HasDerivAt x (d s) s)
    (hy : ∀ s,HasDerivAt y (e s) s) (cd : Continuous d) (ce : Continuous e)
    (zx : x 0=0) (zy : y 0=0) (r : ℝ) :
    (∫ a in (0:ℝ)..r,(∫ b in (0:ℝ)..(r-a),((r-a-b:ℝ):ℂ)*e b)*d a)=
      ∫ a in (0:ℝ)..r,x a*y (r-a) := by
  let F := fun s => ∫ b in (0:ℝ)..s,y b
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun s => (hy s).continuousAt
  have p (s) : HasDerivAt F (y s) s :=
    intervalIntegral.integral_hasDerivAt_right (cy.intervalIntegrable ..)
      cy.stronglyMeasurable.stronglyMeasurableAtFilter cy.continuousAt
  have q (a) : HasDerivAt (fun u => F (r-u)) (-y (r-a)) a := by
    simpa [Function.comp_def] using (p (r-a)).scomp a
      ((hasDerivAt_const a r).sub (hasDerivAt_id' a))
  simp_rw [ramp_parts hy ce zy]
  change (∫ a in (0:ℝ)..r,F (r-a)*d a)=_
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun a _ => q a) (fun a _ => hx a)
    ((cy.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable ..)
    (cd.intervalIntegrable ..)]
  simp [F,zx,mul_comm]

end
end SlabHeat3D
