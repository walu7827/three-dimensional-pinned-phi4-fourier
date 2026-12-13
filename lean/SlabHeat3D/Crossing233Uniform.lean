import SlabHeat3D.Crossing233Identify
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

variable {u v : ℝ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℂ}

/-- Last step of R25 (233). Endpoints of the compact interval are
included. Only subwindows with a common upper endpoint are needed. -/
theorem uniform233 (hu : 0<u) (hv : u<v) (hg : ContinuousOn g (Icc u v))
    (reg : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc u v) ∧
      (∀ t ∈ Icc u v, F n t ∈ Icc (0:ℝ) (1/2)) ∧
      (∀ s ∈ Icc u v, ∀ t ∈ Icc u v, |√(t*F n t)-√(s*F n s)| ≤ √(|t-s|/2)))
    (w : ∀ a ∈ Ioo u v, Tendsto (fun n => ∫ t in a..v, weight233 t*(F n t:ℂ))
      atTop (𝓝 (∫ t in a..v, weight233 t*g t))) :
    TendstoUniformlyOn (fun n t => (F n t:ℂ)) g atTop (Icc u v) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  by_contra bad
  obtain ⟨N,hN⟩ := eventually_atTop.1 reg
  rw [eventually_atTop] at bad
  push Not at bad
  choose j hj x hx far using fun k => bad (max k N)
  have jj : Tendsto j atTop atTop := tendsto_atTop_mono
    (fun k => (le_max_left k N).trans (hj k)) tendsto_id
  have h k := hN (j k) ((le_max_right k N).trans (hj k))
  obtain ⟨t,ht,ψ,mp,y⟩ := isCompact_Icc.tendsto_subseq (x:=x) hx
  obtain ⟨φ,m,f,c,l⟩ := extract233 (F:=F ∘ j ∘ ψ) hu hv.le (fun k => (h (ψ k)).2.1)
    (fun k => (h (ψ k)).2.2)
  have eq : EqOn f g (Icc u v) := by
    apply identify233 hu hv c hg
    intro a ha
    have r := window_limit233 (F:=F ∘ j ∘ ψ ∘ φ) (f:=f) ha
      (fun k => (h (ψ (φ k))).2.1) (fun k => (h (ψ (φ k))).1)
      (fun t ht => l t ht (fun _ => t) (fun _ => ht) tendsto_const_nhds)
    exact tendsto_nhds_unique r
      ((w a ha).comp (jj.comp (mp.tendsto_atTop.comp m.tendsto_atTop)))
  have lim := y.comp m.tendsto_atTop
  have gt := (hg t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨lim,Eventually.of_forall fun k => hx (ψ (φ k))⟩)
  have limit := l t ht (x ∘ ψ ∘ φ) (fun k => hx (ψ (φ k))) lim
  have d := gt.dist limit
  rw [eq ht,dist_self] at d
  obtain ⟨k,hk⟩ := (d.eventually_lt_const he).exists
  exact (far (ψ (φ k))).not_gt hk

end
end SlabHeat3D
