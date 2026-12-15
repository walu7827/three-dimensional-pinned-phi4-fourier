import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # M3, Proposition pr:gap: a compact perturbation gives the gap

Paper (end of the proof of Proposition pr:gap): "Thus `𝒜=m+compact` …
The compact perturbation description gives the gap."

Let `A ≥ 0` on a complex Hilbert space with `A=M+K`, `M` coercive
(`c‖f‖²≤Re⟨Mf,f⟩`, `c>0`, e.g. a multiplier with `inf m>0`) and `K`
compact. If every `f` with `Af=0` lies in a closed subspace `N`, then `A`
has a positive lower bound on `N^⊥`. Proof: a normalized sequence in
`N^⊥` with `⟨Af,f⟩→0` has `Af→0` (via `√A`); along a subsequence `Kf`
converges, so `Mf` converges and coercivity makes `f` Cauchy; the limit is
a unit vector in `N^⊥` annulled by `A`, a contradiction.
-/

namespace SlabHeat3D
open Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped InnerProductSpace

theorem positive_apply_norm_sq_le {A : E →L[ℂ] E} (hA : A.IsPositive) (f : E) :
    ‖A f‖^2 ≤ ‖CFC.sqrt A‖^2*RCLike.re ⟪A f,f⟫_ℂ := by
  have h0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).2 hA
  set S := CFC.sqrt A
  have hS : S*S=A := CFC.sqrt_mul_sqrt_self A h0
  have sa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have e : ⟪A f,f⟫_ℂ=⟪S f,S f⟫_ℂ := by
    rw [← hS,ContinuousLinearMap.mul_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right,sa.adjoint_eq]
  have e2 : RCLike.re ⟪A f,f⟫_ℂ=‖S f‖^2 := by
    rw [e,inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e2]
  have : ‖A f‖ ≤ ‖S‖*‖S f‖ := by
    rw [← hS,ContinuousLinearMap.mul_apply]; exact S.le_opNorm _
  calc ‖A f‖^2 ≤ (‖S‖*‖S f‖)^2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by ring

/-- **A compact perturbation of a coercive operator has a gap off its null space.** -/
theorem gap_of_compact_perturbation {A M K : E →L[ℂ] E} (hA : A.IsPositive) (hAMK : A=M+K) {c : ℝ}
    (hc : 0<c) (hM : ∀ f,c*‖f‖^2 ≤ RCLike.re ⟪M f,f⟫_ℂ) (hK : IsCompactOperator K)
    (N : Submodule ℂ E) (hker : ∀ f,A f=0 → f ∈ N) :
    ∃ δ,0<δ ∧ ∀ f ∈ Nᗮ,δ*‖f‖^2 ≤ RCLike.re ⟪A f,f⟫_ℂ := by
  by_contra hcon
  push_neg at hcon
  -- a normalized sequence with vanishing energy
  have seq (n : ℕ) : ∃ f ∈ Nᗮ,‖f‖=1 ∧ RCLike.re ⟪A f,f⟫_ℂ<1/((n:ℝ)+1) := by
    obtain ⟨g,hg,lt⟩ := hcon (1/((n:ℝ)+1)) (by positivity)
    have g0 : g ≠ 0 := by
      rintro rfl; simp at lt
    have ng : 0<‖g‖ := norm_pos_iff.2 g0
    refine ⟨(‖g‖⁻¹ : ℂ) • g,N.orthogonal.smul_mem _ hg,?_,?_⟩
    · rw [norm_smul]; simp [ng.ne']
    · rw [map_smul,inner_smul_left,inner_smul_right]
      simp only [map_inv₀,Complex.conj_ofReal]
      have : RCLike.re ((‖g‖:ℂ)⁻¹*((‖g‖:ℂ)⁻¹*⟪A g,g⟫_ℂ))=‖g‖⁻¹^2*RCLike.re ⟪A g,g⟫_ℂ := by
        rw [← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,RCLike.re_to_complex,
          Complex.re_ofReal_mul]; ring_nf; rfl
      rw [this]
      have : RCLike.re ⟪A g,g⟫_ℂ<1/((n:ℝ)+1)*‖g‖^2 := lt
      calc ‖g‖⁻¹^2*RCLike.re ⟪A g,g⟫_ℂ<‖g‖⁻¹^2*(1/((n:ℝ)+1)*‖g‖^2) :=
            mul_lt_mul_of_pos_left this (by positivity)
        _ = 1/((n:ℝ)+1) := by field_simp
  choose f hfN hf1 hfe using seq
  -- `Af→0`
  have hAf : Tendsto (fun n => A (f n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have b (n : ℕ) : ‖A (f n)‖ ≤ ‖CFC.sqrt A‖*Real.sqrt (1/((n:ℝ)+1)) := by
      have := positive_apply_norm_sq_le hA (f n)
      have r0 := hA.re_inner_nonneg_left (f n)
      have : ‖A (f n)‖^2 ≤ (‖CFC.sqrt A‖*Real.sqrt (1/((n:ℝ)+1)))^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        exact this.trans (mul_le_mul_of_nonneg_left (hfe n).le (by positivity))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
    refine squeeze_zero (fun n => norm_nonneg _) b ?_
    have : Tendsto (fun n : ℕ => Real.sqrt (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
      simpa using this
    simpa using this.const_mul ‖CFC.sqrt A‖
  -- a convergent subsequence of `Kf`
  obtain ⟨C,hC,sub⟩ := hK.image_closedBall_subset_compact (r:=1)
  have mem (n : ℕ) : K (f n) ∈ C := sub ⟨f n,by simp [hf1 n],rfl⟩
  obtain ⟨y,-,φ,hφ,hy⟩ := hC.tendsto_subseq mem
  -- `Mf` converges, hence `f` is Cauchy
  have hMf : Tendsto (fun n => M (f (φ n))) atTop (𝓝 (-y)) := by
    have : ∀ n,M (f (φ n))=A (f (φ n))-K (f (φ n)) := by
      intro n; rw [hAMK]; simp
    simp_rw [this]
    simpa using (hAf.comp hφ.tendsto_atTop).sub hy
  have low (g : E) : c*‖g‖ ≤ ‖M g‖ := by
    rcases eq_or_ne g 0 with rfl|hg
    · simp
    · have := hM g
      have r := (RCLike.re_le_norm (⟪M g,g⟫_ℂ)).trans (norm_inner_le_norm (M g) g)
      have ng : 0<‖g‖ := norm_pos_iff.2 hg
      nlinarith
  have cs : CauchySeq (fun n => f (φ n)) := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N0,hN0⟩ := Metric.cauchySeq_iff.1 hMf.cauchySeq (c*e) (by positivity)
    refine ⟨N0,fun a ha b hb => ?_⟩
    have := hN0 a ha b hb
    rw [dist_eq_norm,← map_sub] at this
    rw [dist_eq_norm]
    have l := low (f (φ a)-f (φ b))
    nlinarith
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete cs
  have g1 : ‖g‖=1 := by
    have := (continuous_norm.tendsto g).comp hg
    simp only [Function.comp_def,hf1] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  have gN : g ∈ Nᗮ := (Submodule.isClosed_orthogonal N).mem_of_tendsto hg
    (Eventually.of_forall fun n => hfN (φ n))
  have Ag : A g=0 := by
    have := ((A.continuous.tendsto g).comp hg)
    exact tendsto_nhds_unique this (hAf.comp hφ.tendsto_atTop)
  have gN' := hker g Ag
  have : g=0 := by
    have := Submodule.inner_right_of_mem_orthogonal gN' gN
    exact inner_self_eq_zero.1 this
  rw [this,norm_zero] at g1
  exact zero_ne_one g1

end
end SlabHeat3D
