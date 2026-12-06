import SlabHeat3D.LocalBessel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- On each good position slice, the bounded approximations converge
in exactly the angular square norm used in the Fourier sum. -/
theorem wave_slice {f : ℕ → SlabWave → ℂ} {g : SlabWave → ℂ} {K : ℝ}
    (k : 0≤K) (c : ∀ n,Continuous (f n)) (b : ∀ n x,‖f n x‖≤K)
    (h : ∀ᵐ x ∂waveLaw,Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∃ p : ∀ n,MemLp (f n) 2 waveLaw,∃ q : MemLp g 2 waveLaw,
      (∀ n,‖(p n).toLp _‖≤K) ∧
      Tendsto (fun n => (p n).toLp _) atTop (𝓝 (q.toLp _)) := by
  have a n := (c n).aestronglyMeasurable (μ:=waveLaw)
  have m := aestronglyMeasurable_of_tendsto_ae atTop a h
  have d : ∀ᵐ x ∂waveLaw,‖g x‖≤K :=
    h.mono fun x t => le_of_tendsto' t.norm (fun n => b n x)
  have p (n) : MemLp (f n) 2 waveLaw := MemLp.of_bound (a n) K (Eventually.of_forall (b n))
  have q : MemLp g 2 waveLaw := MemLp.of_bound m K d
  refine ⟨p,q,fun n => ?_,?_⟩
  · apply le_of_sq_le_sq _ k
    rw [wave_norm_square]
    have v := integral_mono_of_nonneg (μ:=waveLaw) (f:=fun x => ‖f n x‖^2)
      (Eventually.of_forall fun x => sq_nonneg _) (integrable_const (K^2))
      (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (b n x) 2)
    simpa using v
  · have t : Tendsto (fun n => ∫ x,‖f n x-g x‖^2 ∂waveLaw) atTop
        (𝓝 (∫ _ : SlabWave,(0:ℝ) ∂waveLaw)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (K+K)^2)
        (fun n => ((a n).sub m).norm.pow 2) (integrable_const _)
      · intro n
        filter_upwards [d] with x e
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (b n x) e)) 2
      · filter_upwards [h] with x e
        simpa using ((e.sub (tendsto_const_nhds (x:=g x))).norm.pow 2)
    rw [integral_zero] at t
    apply tendsto_iff_dist_tendsto_zero.mpr
    have eq (n) : dist ((p n).toLp _) (q.toLp _) =
        √(∫ x,‖f n x-g x‖^2 ∂waveLaw) := by
      have e := wave_norm_square ((p n).sub q)
      simp only [Pi.sub_apply] at e
      rw [dist_eq_norm,←MemLp.toLp_sub,←e,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [eq]
    simpa using t.sqrt

end
end SlabHeat3D
