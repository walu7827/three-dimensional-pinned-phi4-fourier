import SlabHeat3D.SpatialInputs
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Local uniformity in wave number on the three-torus, for the fixed
short clock in R9 §3. The slow position is absent from the bare line. -/
theorem shift_line_near {ν δ : ℝ} (hν : 0<ν) (p : 0<δ) (u : ℝ) :
    ∃ r : ℝ,0<r ∧ ∀ t,dist t u<r →
      ∀ x i j,‖lineSymbol ν t x i j-lineSymbol ν u x i j‖≤δ := by
  let K := WaveCircle × WaveCircle × WaveCircle
  have near (i j : Bool) : ∀ᶠ t in 𝓝 u,∀ x : PacketPoint,
      ‖lineSymbol ν t x i j-lineSymbol ν u x i j‖≤δ := by
    let F : ℝ → C(K,ℂ) := fun t => ⟨fun k => lineSymbol ν t (0,k) i j,
      (line_symbol_cont hν t i j).comp (continuous_const.prodMk continuous_id)⟩
    have c : Continuous F := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : ℝ × K => lineSymbol ν z.1 (0,z.2) i j)
      have w : Continuous (fun z : ℝ × K => bareFrequency ν (0,z.2)) :=
        (dispersion_cont ν).comp (continuous_const.prodMk continuous_snd)
      have a (b : Bool) : Continuous (fun z : ℝ × K => inverseScale (bareFrequency ν (0,z.2)) b) := by
        unfold inverseScale
        split
        · exact continuous_const
        · exact (Complex.continuous_ofReal.comp w).inv₀
            (fun z => by change (bareFrequency ν (0,z.2):ℂ) ≠ 0; exact_mod_cast (bare_frequency_pos hν (0,z.2)).ne')
      unfold lineSymbol polarSymbol lineRate
      dsimp only
      apply Continuous.mul _ (a j)
      apply (a i).mul
      apply continuous_finset_sum
      intro s _
      fun_prop
    filter_upwards [c.continuousAt.eventually (Metric.ball_mem_nhds (F u) p)] with t h
    intro x
    rw [←dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f:=F t) (g:=F u) x.2).trans
      (Metric.mem_ball.mp h).le
  have all : ∀ᶠ t in 𝓝 u,∀ i j x,‖lineSymbol ν t x i j-lineSymbol ν u x i j‖≤δ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => near i j
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp all
  exact ⟨r,rp,fun _ h x i j => b (Metric.mem_ball.mpr h) i j x⟩

/-- A finite collection of local approximations suffices for the integral.
The weights are continuous also outside the interval, for entrywise integration. -/
theorem shift_time_cover {L : ℝ} (p : 0≤L) (r : ℝ → ℝ) (rp : ∀ u,0<r u) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℝ) (w : ι → ℝ → ℝ),
      (∀ i,Continuous (w i)) ∧ (∀ i t,0≤w i t) ∧
      (∀ t ∈ Icc (0:ℝ) L,∑ i,w i t=1) ∧
      ∀ i t,w i t≠0 → dist t (u i)<r (u i) := by
  classical
  obtain ⟨s,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).elim_finite_subcover
    (fun u => Metric.ball u (r u)) (fun _ => Metric.isOpen_ball)
    (fun t _ => mem_iUnion.mpr ⟨t,Metric.mem_ball_self (rp t)⟩)
  let v := fun i : s => fun t : ℝ => max 0 (r i-dist t (i:ℝ))
  let d := fun t => ∑ i,v i t
  have c (i) : Continuous (v i) := by unfold v; fun_prop
  have cd : Continuous d := continuous_finset_sum _ fun i _ => c i
  have pos (t) (ht : t ∈ Icc (0:ℝ) L) : 0<d t := by
    obtain ⟨u,hu⟩ := mem_iUnion.mp (b ht)
    obtain ⟨i,h⟩ := mem_iUnion.mp hu
    exact sum_pos' (fun _ _ => le_max_left _ _)
      ⟨⟨u,i⟩,mem_univ _,(sub_pos.mpr (Metric.mem_ball.mp h)).trans_le (le_max_right _ _)⟩
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr p) cd.continuousOn
  have q (t) : 0<max (d x) (d t) := (pos x hx).trans_le (le_max_left _ _)
  refine ⟨s,inferInstance,Subtype.val,fun i t => v i t/max (d x) (d t),
    fun i => (c i).div (continuous_const.max cd) (fun t => (q t).ne'),
    fun i t => div_nonneg (le_max_left _ _) (q t).le,?_,?_⟩
  · intro t ht
    rw [←sum_div,max_eq_right (m ht)]
    exact div_self (pos t ht).ne'
  · intro i t h
    by_contra! e
    exact h (by simp [v,max_eq_left (sub_nonpos.mpr e)])

end
end SlabHeat3D
