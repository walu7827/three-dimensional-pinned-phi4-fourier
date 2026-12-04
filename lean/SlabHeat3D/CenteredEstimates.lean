import SlabHeat3D.MovingCenter
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

variable {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}

/-- The error scales with the spatial separation even when the
parameters are much farther from their reference values. -/
theorem centered_estimates (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      let d := p.2-c p.1
      ‖shape f s p-d‖≤ε*‖d‖ ∧
      |meanCurv f s p-meanCurv f s (p.1,c p.1)|≤ε*‖d‖ := by
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have a := ((shape_smooth h.smooth s).hasStrictFDerivAt nz).isLittleO.bound he
  have t := ((mean_smooth h.smooth s).hasStrictFDerivAt nz).isLittleO.bound he
  have j : Tendsto (fun p : PlanePoint => (p.1,c p.1)) (𝓝 (b,0)) (𝓝 (b,0)) := by
    have e : ContinuousAt (fun p : PlanePoint => (p.1,c p.1)) (b,0) :=
      continuousAt_fst.prodMk (hc.smooth.continuousAt.comp continuousAt_fst)
    simpa only [hc.origin] using e.tendsto
  have k := tendsto_id.prodMk_nhds j
  have l : Tendsto Prod.fst (𝓝 ((b,0) : PlanePoint)) (𝓝 b) := continuous_fst.continuousAt
  filter_upwards [k.eventually a,k.eventually t,l.eventually hc.zero] with p ea et ez
  have diff : p-(p.1,c p.1)=axis (p.2-c p.1) := Prod.ext (sub_self _) rfl
  have n (u : Direction) : ‖axis u‖=‖u‖ := by
    rw [axis,Prod.norm_def]
    simp
  simp only [id_eq,diff,ez,sub_zero,(curvature_derivative h hn _).1,n] at ea
  simp only [id_eq,diff,(curvature_derivative h hn _).2,sub_zero,n,Real.norm_eq_abs] at et
  exact ⟨ea,et⟩

theorem centered_matrix (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      let d := p.2-c p.1
      let t := meanCurv f s (p.1,c p.1)
      let H := fderiv ℝ (fderiv ℝ f) p
      |s*H ax ax-(t+d.1)|≤ε*‖d‖ ∧ |s*H ay ay-(t-d.1)|≤ε*‖d‖ ∧
      |s*H ax ay+d.2|≤ε*‖d‖ ∧ |s*H ay ax+d.2|≤ε*‖d‖ := by
  filter_upwards [centered_estimates h hn hc (half_pos he),h.smooth.eventually (by simp)]
    with p e g
  dsimp only at e ⊢
  obtain ⟨a,t⟩ := e
  have x := (norm_fst_le _).trans a
  have y := (norm_snd_le _).trans a
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,abs_le] at x y
  rw [abs_le] at t
  obtain ⟨xx,yy,xy,yx⟩ := curvature_entries g s
  rw [xx,yy,xy,yx]
  simp only [abs_le,Prod.fst_sub,Prod.snd_sub]
  have r := mul_nonneg he.le (norm_nonneg (p.2-c p.1))
  constructor
  · constructor <;> linarith only [x,t]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith only [x,y,t,r]

theorem center_is_scalar (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ u in 𝓝 b,
      let p := (u,c u)
      let H := fderiv ℝ (fderiv ℝ f) p
      s*H ax ax=meanCurv f s p ∧ s*H ay ay=meanCurv f s p ∧ H ax ay=0 ∧ H ay ax=0 := by
  have t : Tendsto (fun u => (u,c u)) (𝓝 b) (𝓝 (b,0)) := by
    simpa only [hc.origin] using (tendsto_id (x := 𝓝 b)).prodMk_nhds hc.smooth.continuousAt.tendsto
  filter_upwards [hc.zero,t.eventually (h.smooth.eventually (by simp))] with u e g
  simpa [e,hn] using curvature_entries g s

end Dispersion

end
end SlabHeat3D
