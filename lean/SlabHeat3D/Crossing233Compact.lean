import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open BoundedContinuousFunction
variable {u v : ℝ} {F : ℕ → ℝ → ℝ}

/-- R25 §3. Extract the square roots on a compact positive time interval.
The limit of the readings also holds at moving times in that interval. -/
theorem extract233 (hu : 0<u) (hv : u≤v)
    (b : ∀ n, ∀ t ∈ Icc u v, F n t ∈ Icc (0:ℝ) (1/2))
    (d : ∀ n, ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
      |√(t*F n t)-√(s*F n s)| ≤ √(|t-s|/2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℂ, ContinuousOn f (Icc u v) ∧
      ∀ t ∈ Icc u v, ∀ y : ℕ → ℝ, (∀ n, y n ∈ Icc u v) → Tendsto y atTop (𝓝 t) →
        Tendsto (fun n => (F (φ n) (y n) : ℂ)) atTop (𝓝 (f t)) := by
  let G : ℕ → Icc u v → ℝ := fun n t => √(t.1*F n t)
  have equi : Equicontinuous G := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro e he
    refine ⟨e^2,by positivity,fun y hy n => ?_⟩
    rw [dist_comm,Subtype.dist_eq,Real.dist_eq] at hy
    rw [Real.dist_eq]
    exact (d n y y.2 x x.2).trans_lt ((Real.sqrt_lt' he).mpr (by nlinarith))
  let C : ℕ → Icc u v →ᵇ ℝ := fun n => mkOfCompact ⟨G n,equi.continuous n⟩
  have comp : IsCompact (closure (Set.range C)) := by
    apply arzela_ascoli (Icc (0:ℝ) √v) isCompact_Icc
    · rintro _ x ⟨n,rfl⟩
      refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ?_⟩
      exact (mul_le_of_le_one_right (hu.le.trans x.2.1)
        ((b n x x.2).2.trans (by norm_num))).trans x.2.2
    · intro x
      apply Metric.equicontinuousAt_iff_right.mpr
      intro e he
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (equi x) e he] with y h
      rintro ⟨_,n,rfl⟩
      exact h n
  obtain ⟨g,_,φ,hφ,hg⟩ := comp.tendsto_subseq (x:=C)
    (fun n => subset_closure (Set.mem_range_self n))
  let f := fun t => ((g (projIcc u v hv t)^2/t : ℝ) : ℂ)
  have gc := g.continuous.comp (continuous_projIcc (h:=hv))
  refine ⟨φ,hφ,f,Complex.continuous_ofReal.comp_continuousOn
    ((gc.pow 2).continuousOn.div continuousOn_id (fun x hx => (hu.trans_le hx.1).ne')),?_⟩
  intro t ht y hy h
  let z : ℕ → Icc u v := fun n => ⟨y n,hy n⟩
  have gz : Tendsto (fun n => C (φ n) (z n)) atTop (𝓝 (g (projIcc u v hv t))) := by
    have ty := (gc.tendsto t).comp h
    rw [tendsto_iff_dist_tendsto_zero]
    have k := hg.dist (tendsto_const_nhds (x:=g))
    rw [dist_self] at k
    have w := ty.dist (tendsto_const_nhds (x:=g (projIcc u v hv t)))
    simp only [Function.comp_apply,dist_self] at w
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa only [zero_add] using k.add w)
    simp only [Function.comp_apply,projIcc_of_mem hv (hy n)]
    exact (dist_triangle _ (g (z n)) _).trans (add_le_add_left
      (dist_coe_le_dist (f:=C (φ n)) (g:=g) (z n)) _)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((gz.pow 2).div h (hu.trans_le ht.1).ne')).congr' ?_
  filter_upwards with n
  have yp := hu.trans_le (hy n).1
  change ((√(y n*F (φ n) (y n))^2/y n:ℝ):ℂ)=_
  rw [Real.sq_sqrt (mul_nonneg yp.le (b _ _ (hy n)).1),mul_div_cancel_left₀ _ yp.ne']

end
end SlabHeat3D
