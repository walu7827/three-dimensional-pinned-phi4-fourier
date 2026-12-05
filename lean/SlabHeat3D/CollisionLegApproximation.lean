import SlabHeat3D.CollisionLegControl
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


theorem collision_test_integrable {μ : Measure FreeWaves} [IsFiniteMeasure μ]
    {σ : Measure SlabWave} (z : σ collisionSeam=0)
    (b : ∀ i : Fin 4,μ.map (fun k => collisionWaves k i)≤σ)
    (f : FreeWaves → ℂ) {M : ℝ} (m : ∀ k,‖f k‖≤M)
    (c : ∀ k,(∀ i,collisionWaves k i ∉ collisionSeam) → ContinuousAt f k) :
    Integrable f μ := by
  have a : ∀ᵐ w ∂σ,w ∉ collisionSeam := by simpa [ae_iff] using z
  have t : ∀ᵐ k ∂μ,∀ i,collisionWaves k i ∉ collisionSeam := by
    rw [ae_all_iff]
    intro i
    exact ae_of_ae_map (collision_leg_cont i).measurable.aemeasurable
      (a.filter_mono (Measure.absolutelyContinuous_of_le (b i)).ae_le)
  have u : ContinuousOn f {k | ContinuousAt f k} := fun _ h => h.continuousWithinAt
  have v := u.aestronglyMeasurable (μ := μ) (measurableSet_of_continuousAt f)
  rw [Measure.restrict_eq_self_of_ae_mem (s := {k | ContinuousAt f k}) (t.mono c)] at v
  exact Integrable.of_bound v M (Eventually.of_forall m)

/-- R6 before (54). Use a common continuous cutoff on each leg. The
single-leg L¹ error is confined to an open set of arbitrarily small
majorant mass. All four factors retain their uniform bound. -/
theorem collision_leg_approximation {σ : Measure SlabWave} [IsFiniteMeasure σ]
    (z : σ collisionSeam=0) (f : FreeWaves → ℂ) {M : ℝ} (m : ∀ k,‖f k‖≤M)
    (c : ∀ k,(∀ i,collisionWaves k i ∉ collisionSeam) → ContinuousAt f k)
    {ε : ℝ} (h : 0<ε) :
    ∃ g : FreeWaves → ℂ,Continuous g ∧ ∀ μ : Measure FreeWaves,
      IsFiniteMeasure μ → (∀ i : Fin 4,μ.map (fun k => collisionWaves k i)≤σ) →
      dist (∫ k,f k ∂μ) (∫ k,g k ∂μ)<ε := by
  have M0 := (norm_nonneg _).trans (m 0)
  let δ := ε/(8*M+1)
  have dp : 0<δ := by unfold δ; positivity
  obtain ⟨U,s,o,b⟩ := collisionSeam.exists_isOpen_lt_of_lt (μ := σ)
    (ENNReal.ofReal δ) (by rw [z]; exact ENNReal.ofReal_pos.mpr dp)
  have small : σ.real U<δ := by
    simpa [Measure.real,ENNReal.toReal_ofReal dp.le] using
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top b)
  obtain ⟨V,v,t,j⟩ := collision_seam_closed.isCompact.exists_isOpen_closure_subset
    (o.mem_nhdsSet.mpr s)
  obtain ⟨χ,zero,one,ran⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure o.isClosed_compl (Set.disjoint_left.mpr (fun _ hx hy => hy (j hx)))
  let w := fun k => ∏ i : Fin 4,χ (collisionWaves k i)
  have cw : Continuous w := continuous_finset_prod _ fun i _ =>
    χ.continuous.comp (collision_leg_cont i)
  have bound (k) : |w k|≤1 := by
    unfold w
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ =>
      (abs_of_nonneg (ran _).1).trans_le (ran _).2)
  let g := fun k => (w k:ℂ)*f k
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro k
    by_cases a : ∀ i,collisionWaves k i ∉ collisionSeam
    · exact (Complex.continuous_ofReal.comp cw).continuousAt.mul (c k a)
    · push Not at a
      obtain ⟨i,hi⟩ := a
      apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(collision_leg_cont i).continuousAt.preimage_mem_nhds
        (v.mem_nhds (t hi))] with y hy
      have e : w y=0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (zero (subset_closure (show collisionWaves y i ∈ V from hy)))
      simp [g,e]
  refine ⟨g,cg,?_⟩
  intro μ hμ a
  let A := ⋃ i : Fin 4,(fun k => collisionWaves k i) ⁻¹' U
  have off (k) (n : k ∉ A) : f k-g k=0 := by
    have e : w k=1 := Finset.prod_eq_one fun i _ =>
      one (show collisionWaves k i ∈ Uᶜ from fun h => n (Set.mem_iUnion.mpr ⟨i,h⟩))
    simp [g,e]
  have est (k) : ‖f k-g k‖≤2*M := by
    have q : ‖g k‖≤M := by
      rw [show g k=(w k:ℂ)*f k from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bound k)).trans (m k)
    linarith [norm_sub_le (f k) (g k),m k]
  rw [dist_eq_norm,←integral_sub (collision_test_integrable z a f m c)
    (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero off]
  apply lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const
    (measure_lt_top μ A) (fun k _ => est k))
  have u := (collision_leg_union_bound a o).trans (mul_le_mul_of_nonneg_left small.le
    (by norm_num : (0:ℝ)≤4))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by positivity : 0≤2*M))
  have e : δ*(8*M+1)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

end
end SlabHeat3D
