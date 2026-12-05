import SlabHeat3D.LabelledDensity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

variable {ν B A H L G : ℝ}

/-- R21 (187) and the short interval bound with R13's half-line matrix.
The constants precede all boards and frequency weights. -/
theorem face_labelled_bounds (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (lp : 0≤L) (hp : 1≤H) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      densityCut n≤B*n ∧ ∀ M : ℕ,∀ [NeZero M],∀ x : InputBoard ν A H n M,∀ c : InputClock B L,
        TimeDensityBounds B n C (e n)
            (labelledDensity hν x c (faceHessian (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs))) := by
  obtain ⟨C,cp,e,z,p⟩ := density_intervals hν hb ha lp (by norm_num : (0:ℝ)≤(1/2)/2) hp
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n h hn
  refine ⟨h.1,?_⟩
  intro M inst x c
  rw [←face_density_labelled]
  let y := faceDensityInput hν x c
  exact ⟨y.density_cont hν hb hn,(h.2 y).1,(h.2 y).2⟩

/-- The general test uses the initial Hessian bound G, before transport,
frequency integration and the factor 1/n. -/
theorem bulk_labelled_bounds (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (lp : 0≤L)
    (gp : 0≤G) (hp : 1≤H) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      densityCut n≤B*n ∧ ∀ M : ℕ,∀ [NeZero M],∀ x : InputBoard ν A H n M,∀ c : InputClock B L,
        ∀ F : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ,
          (∀ a b,F a b=F b a) → PairBound F G →
          TimeDensityBounds B n C (e n)
            (labelledDensity hν x c (bulkHessian (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs) F B)) := by
  obtain ⟨C,cp,e,z,p⟩ := density_intervals hν hb ha lp (by positivity : 0≤B*G/2) hp
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n h hn
  refine ⟨h.1,?_⟩
  intro M inst x c F sym op
  rw [←bulk_density_labelled hν hn x c hb.le F sym gp op]
  let y := bulkDensityInput hν x c hn hb.le F gp op
  exact ⟨y.density_cont hν hb hn,(h.2 y).1,(h.2 y).2⟩

end
end SlabHeat3D
