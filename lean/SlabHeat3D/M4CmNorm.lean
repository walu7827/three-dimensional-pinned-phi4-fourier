import SlabHeat3D.M4DirLevelConc

/-!
# M4: the commutator term of the level inequality is bounded

The remainder of `level_slab` contains `‖6C_m(t)‖e` with `e=κ_e/n`, where
`C_m(t)=\sum_r[φ_r]_{pos}(\mathsf J H_r-H_r\mathsf J)` is the commutator of the bare periodic generator
with the kernels of the correction. Here `‖C_m(t)‖\le K_C` uniformly in the slab and in
`t\in[0,T_0]` (`Cm_norm`): `‖[φ]_{pos}‖\le G_φ^3` (`posJ_norm_le`, `phi3_ok`),
`‖H_r‖\le G_H` (`gW_HmC_vec`), `‖\mathsf J‖\le\sqrt{ν^2+12}` (`perGen_mat_norm`). So the term is
`n^{-1}` times a factor `C^j` and is `n`-small.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem perGen_mat_norm {n M : ℕ} [NeZero M] {ν : ℝ} (hν : 0<ν) : ‖perGen ν n M‖ ≤ Real.sqrt (ν^2+12) := by
  have hL : LeftEig pe (perGen ν n M) (fun β => Complex.I*lam ν β) :=
    leftEig_of_skew (perGen_tr hν) (perGen_eig hν)
  have hb : ∀ β : SlabGrid n M × Bool,‖Complex.I*(lam ν β:ℂ)‖ ≤ Real.sqrt (ν^2+12) := by
    intro β
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact lam_abs_le β
  exact mat_norm_of_vec _ (Real.sqrt_nonneg _) (left_vec_norm hL hb)

theorem Cm_norm {ι : Type} [DecidableEq ι] {ν : ℝ} (p : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) {T : ℝ} (hT0 : 0 ≤ T) :
    ∃ KC : ℝ,0 ≤ KC ∧ ∀ (n M : ℕ) [NeZero M],∀ t ∈ Set.Icc 0 T0,
      ‖∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),posJ (n:=n) (M:=M)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
            (perGen ν n M*HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)-
              HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)*
                perGen ν n M)‖ ≤ KC := by
  obtain ⟨Lφ,Gφ,hLφ,hGφ,hφ⟩ := phi3_ok S T0 hc
  obtain ⟨Gg,Lg,hGg,hLg,hWg,-,hflg⟩ := gW_ok p S TE TO (fun i _ => hT i)
  set GH := T*(Gg*(1/ν^2))^3/(2*ν)
  have hGH : 0 ≤ GH := div_nonneg (mul_nonneg hT0 (pow_nonneg (mul_nonneg hGg (by positivity)) 3)) (by positivity)
  set W := Real.sqrt (ν^2+12)
  set card := (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)) : ℝ)
  refine ⟨card*(Gφ^3*(2*(W*GH))),by positivity,fun n M _ t ht => ?_⟩
  have hHr : ∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),‖HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)‖ ≤ GH :=
    fun r => mat_norm_of_vec _ hGH (gW_HmC_vec p S TE TO hWg hflg hT0 r)
  have hP := perGen_mat_norm (n:=n) (M:=M) p
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  refine (norm_sum_le _ _).trans ?_
  have one : ∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      ‖posJ (n:=n) (M:=M) (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
        (perGen ν n M*HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)-
          HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)*
            perGen ν n M)‖ ≤ Gφ^3*(2*(W*GH)) := by
    intro r
    set H := HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)
    refine (norm_mul_le _ _).trans (mul_le_mul (posJ_norm_le (pow_nonneg hGφ 3) ((hφ t ht τ hτ r).2)) ?_
      (norm_nonneg _) (pow_nonneg hGφ 3))
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖perGen ν n M*H‖ ≤ W*GH := (norm_mul_le _ _).trans (mul_le_mul hP (hHr r) (norm_nonneg _) hW0)
    have a2 : ‖H*perGen ν n M‖ ≤ W*GH := (norm_mul_le _ _).trans (by
      rw [mul_comm W]; exact mul_le_mul (hHr r) hP (norm_nonneg _) hGH)
    linarith
  refine (sum_le_sum fun r _ => one r).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end
end SlabHeat3D
