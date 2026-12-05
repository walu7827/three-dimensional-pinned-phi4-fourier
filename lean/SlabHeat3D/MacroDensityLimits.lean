import SlabHeat3D.WeakDensityRepresentation
import SlabHeat3D.FiniteDensitySum
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {ν B A H L G : ℝ} {n : ℕ}

/-- R21 §5 for a fixed finite combination. The coefficients may
depend on the board, including the n/N normalization. There is no
uniformity in the number of tests. Apply time_bounds_rescale for
(188) and (189), or time_bounds_weak for the weak limit statement. -/
theorem finite_input_density (ι : Type*) [Fintype ι]
    (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (lp : 0≤L) (gp : 0≤G) (hp : 1≤H)
    {K : ℝ} (kp : 0≤K) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : ι → DensityInput ν B A H L G n,∀ z : ι → ℂ,(∀ i,‖z i‖≤K) →
      TimeDensityBounds B n C (e n) (fun t => ∑ i,z i*(y i).density hν t) := by
  obtain ⟨C,cp,e,zero,p⟩ := density_intervals hν hb ha lp gp hp
  let d : ℝ := Fintype.card ι
  refine ⟨K*d*C,by unfold d; positivity,fun n => K*d*e n,
    by simpa using zero.const_mul (K*d),?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n h hn
  intro y z hz
  exact finite_time_bounds kp z hz _ fun i =>
    ⟨(y i).density_cont hν hb hn,(h.2 (y i)).1,(h.2 (y i)).2⟩

/-- Subsequential measure limits, expressed by their values on all
continuous tests. N is any sequence tending to infinity. -/
theorem time_bounds_weak (hb : 0<B) {C : ℝ} (cp : 0≤C)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (j : ℕ → ℝ → ℂ) {e : ℕ → ℝ} (zero : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop,TimeDensityBounds B (N i) C (e i) (j i))
    (limit : (ℝ → ℂ) → ℂ)
    (conv : ∀ a : ℝ → ℂ,Continuous a →
      Tendsto (fun i => ∫ x in Icc (0:ℝ) B,a x*((N i:ℂ)*j i ((N i:ℝ)*x)))
        atTop (𝓝 (limit a))) :
    ∃ v : ℝ → ℂ,MemLp v 2 (volume.restrict (Icc (0:ℝ) B)) ∧
      ∀ a : ℝ → ℂ,Continuous a → limit a=∫ x in Icc (0:ℝ) B,a x*v x := by
  apply weak_density_representation cp (fun i x => (N i:ℂ)*j i ((N i:ℝ)*x))
    (fun i => macroLong (N i) (j i)) zero _ limit conv
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0),
    hn.eventually (sublinear_duration (by norm_num : (9:ℝ)/10<1) hb)] with i p pos le
  obtain ⟨_,m,q,_,r,_⟩ := time_bounds_rescale hb pos le cp p
  have c := p.cont
  exact ⟨by fun_prop,m,q,r⟩

theorem weak_input_density (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 1≤H)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (y : ∀ i,DensityInput ν B A H L G (N i)) (limit : (ℝ → ℂ) → ℂ)
    (conv : ∀ a : ℝ → ℂ,Continuous a →
      Tendsto (fun i => ∫ x in Icc (0:ℝ) B,a x*((N i:ℂ)*(y i).density hν ((N i:ℝ)*x)))
        atTop (𝓝 (limit a))) :
    ∃ v : ℝ → ℂ,MemLp v 2 (volume.restrict (Icc (0:ℝ) B)) ∧
      ∀ a : ℝ → ℂ,Continuous a → limit a=∫ x in Icc (0:ℝ) B,a x*v x := by
  obtain ⟨C,cp,e,zero,p⟩ := density_intervals hν hb ha lp gp hp
  apply time_bounds_weak hb cp hn (fun i => (y i).density hν) (zero.comp hn) _ limit conv
  filter_upwards [hn.eventually p,hn.eventually (eventually_gt_atTop 0)] with i h pos
  exact ⟨(y i).density_cont hν hb pos,(h.2 (y i)).1,(h.2 (y i)).2⟩

end
end SlabHeat3D
