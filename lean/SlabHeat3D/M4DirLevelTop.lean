import SlabHeat3D.M4DirLevelAux

/-!
# M4, pr:dir-energy: the last level, `\mathcal J(a)\ge0`

directional.tex, proof of pr:dir-energy: "at the last level `\mathcal J(a)\ge0` allows the main term
of the second line to be added to the upper bound". eq:dir-J defines `\mathcal J(a)` for a positive
symbol `a`: it is the integral of `a(k_1)a(k_2)a(k_3)` against a nonnegative measure.

* `aW_nonneg`: for `τ` small the weight `a=1+τb=\sum_rφ_rg_r` is nonnegative, uniformly in `t∈[0,T_0]`,
  `x∈[0,1]` and the wave number.
* `jsym_nonneg`: then the symbol of the quantized return `\mathcal Q` (`mainJ`) is pointwise
  `6\sum_rφφφ\,\mathrm{jLim}=\mathcal J(a)\ge0` (`jLim_tri_false`).
* `mainJ_P1`: (P1) (`p1_ten_U`) turns this into `W_h(\mathcal Q)\ge-ζW_h(1)-CW_h(E_R)` on every leg.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [DecidableEq ι]

/-- **The weight `a=1+τb` is nonnegative for small `τ`.** -/
theorem aW_nonneg {ν : ℝ} (p : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) :
    ∃ A : ℝ,0 ≤ A ∧ ∀ t ∈ Set.Icc 0 T0,∀ τ ∈ Set.Icc (0:ℝ) 1,τ*A ≤ 1 → ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y,
      0 ≤ ∑ r,phiW τ S c d t r x*gW ν S (fun i => TE i) (fun i => TO i) r false y := by
  obtain ⟨Gw,Lw,hGw,hLw,w,-,-⟩ := gW_ok p S TE TO hT
  obtain ⟨L,G,hL,hG,hφ⟩ := phiW_ok S T0 hc
  set K := Fintype.card ({i // i ∈ S} × Bool)
  refine ⟨K*(G*Gw),by positivity,fun t ht τ hτ hτA x hx y => ?_⟩
  rw [Fintype.sum_option]
  simp only [phiW,gW,one_mul]
  have hb : ∀ q : {i // i ∈ S} × Bool,|τ*gB S c d t q x*aB ν S (fun i => TE i) (fun i => TO i) q false y| ≤
      τ*(G*Gw) := by
    intro q
    have h1 : |gB S c d t q x| ≤ G := by
      have := (hφ t ht 1 ⟨zero_le_one,le_rfl⟩ (some q)).2 x hx
      simpa [phiW] using this
    have h2 : |aB ν S (fun i => TE i) (fun i => TO i) q false y| ≤ Gw := by
      have := (w (fun _ => some q)).bound 0 false y
      simpa [gW] using this
    rw [abs_mul,abs_mul,abs_of_nonneg hτ.1,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hG) hτ.1
  have hs : |∑ q : {i // i ∈ S} × Bool,τ*gB S c d t q x*aB ν S (fun i => TE i) (fun i => TO i) q false y| ≤
      K*(τ*(G*Gw)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => hb q).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  have e : (K:ℝ)*(τ*(G*Gw))=τ*(K*(G*Gw)) := by ring
  have := neg_abs_le (∑ q : {i // i ∈ S} × Bool,τ*gB S c d t q x*aB ν S (fun i => TE i) (fun i => TO i) q false y)
  linarith

/-- **`\mathcal J(a)\ge0`**: the symbol of the quantized return is pointwise nonnegative when `a\ge0`. -/
theorem jsym_nonneg {ν : ℝ} (p : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ)) {Gw : ℝ}
    (w : ∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),WtOK ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) Gw)
    (hg : ∀ r s k,gW ν S (fun i => TE i) (fun i => TO i) r (!s) (-k)=gW ν S (fun i => TE i) (fun i => TO i) r s k)
    {τ t x : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (ha : ∀ y,0 ≤ ∑ r,phiW τ S c d t r x*gW ν S (fun i => TE i) (fun i => TO i) r false y) (s : Bool) (k : SlabWave) :
    0 ≤ ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      (phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
        (6*jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k) := by
  have h := jLim_tri_false p w hg (fun r => phiW τ S c d t r x) s k
  have e : ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      (phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
        (6*jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k)=6*∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
          phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x*
            jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e,h]
  refine mul_nonneg (by norm_num) (mul_nonneg (by norm_num) ?_)
  unfold retJ
  exact MeasureTheory.integral_nonneg fun q => mul_nonneg (mul_nonneg (ha _) (ha _)) (ha _)

/-- **(P1) for the quantized return `\mathcal Q`.** When `a=1+τb\ge0` on `[0,1]`, every leg reads
`W_h(\mathcal Q)\ge-ζW_h(1)-CW_h(E_R)`, uniformly in `t∈[0,T_0]` and `τ∈[0,1]`. -/
theorem mainJ_P1 {ν : ℝ} (p : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T0,∀ τ ∈ Set.Icc (0:ℝ) 1,
      (∀ x ∈ Set.Icc (0:ℝ) 1,∀ y,0 ≤ ∑ r,phiW τ S c d t r x*gW ν S (fun i => TE i) (fun i => TO i) r false y) →
      ∀ n ≥ N,∀ M (_ : NeZero M) (j : ℕ) (Sm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      Sm.PosSemidef → ∀ (h : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      -ζ*wLeg Sm h 1 Z-C*wLeg Sm h (faceBand R) Z ≤
        wLeg Sm h (mainJ (n:=n) (M:=M) ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t) Z := by
  classical
  obtain ⟨Gw,Lw,hGw,hLw,w,-,hg⟩ := gW_ok p S TE TO hT
  obtain ⟨L3,G3,hL3,hG3,h3⟩ := phi3_ok S T0 hc
  set A' : (Fin 3 → Option ({i // i ∈ S} × Bool)) → Bool → SlabWave → ℝ :=
    fun r s k => 6*jLim ν (fun l => gW ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) (r l)) s k with hA'
  have hA : ∀ r s,Continuous (A' r s) := fun r s => continuous_const.mul (jLim_cont p (w r) s)
  obtain ⟨R,N,C,hC,hP⟩ := p1_ten_U A' hA hζ (pow_nonneg hG3 3) (by positivity : (0:ℝ) ≤ 3*G3^2*L3)
  refine ⟨R,N,C,hC,fun t ht τ hτ ha n hn M _ j Sm hSm h Z => ?_⟩
  set g' : (Fin 3 → Option ({i // i ∈ S} × Bool)) → ℝ → ℝ :=
    fun r x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x with hg'
  have hP' := hP g' (fun r x hx => (h3 t ht τ hτ r).2 x hx) (fun r x hx y hy => (h3 t ht τ hτ r).1 x hx y hy)
    (fun u hu s k => jsym_nonneg p S TE TO w hg (ha u hu) s k) n hn M ‹_› j Sm hSm h Z
  have hid : quantSymC (n:=n) (M:=M) g' A'=mainJ (n:=n) (M:=M) ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t := by
    simp only [hg',hA',quantSymC_smulA,mainJ]
    rw [quantSymC_split (fun (r : Fin 3 → Option ({i // i ∈ S} × Bool)) x =>
      phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)]
  rwa [hid] at hP'

end
end SlabHeat3D
