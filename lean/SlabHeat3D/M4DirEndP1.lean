import SlabHeat3D.M4DirMainSplit

/-!
# M4, pr:dir-energy: (P1) at the endpoints of the weight

directional.tex, proof of pr:dir-energy: "Compare the endpoints leg by leg. If `P` applies `S(0)` on
any subset of the other legs, (P1) on `P^{1/2}Z` gives `⟨PS_h(0)⟩_Z\ge(1+ξ_0/2)⟨P⟩_Z-η_*` […].
Similarly at `T_0`." With le:dir-strict in the form `dir_strict_frozen`, `1+τb(0)\ge1+κτ` and
`1+τb(T_0)\le1-κτ` on `[0,1]`. Writing the symbol of `σ[b]-κ` (`σ=±1`) as one quantized product
and applying (P1) with uniform constants (`p1_ten_U`) gives, on every leg of every tensor,
`(κτ-ζ)W_r(1)-CW_r(E_R)\leστW_r([b](t_0))` (`end_P1`). The face band `E_R` is the additive error.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν : ℝ} {ι : Type}

/-- **(P1) at an endpoint of the weight.** If `κτ\leστb(t_0,x,k)` for `x∈[0,1]`, then on every leg
`(κτ-ζ)W_r(1)-CW_r(E_R)\leστW_r([b](t_0))`, with `R,N,C` uniform in `t_0∈[0,T_0]`. -/
theorem end_P1 (S : Finset ι) {TE TO : ι → C(SlabWave,ℝ)}
    (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (τ κ σ : ℝ) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ t0 ∈ Set.Icc 0 T0,(∀ x,0 ≤ x → x ≤ 1 → ∀ k,κ*τ ≤ σ*(τ*b t0 x k)) →
      ∀ n ≥ N,∀ M (_ : NeZero M) (j : ℕ)
      (Sm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Sm.PosSemidef → ∀ (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      (κ*τ-ζ)*wLeg Sm r 1 Z-C*wLeg Sm r (faceBand R) Z ≤
        (σ*τ)*wLeg Sm r (quantSymC (gB S c d t0) (aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)))) Z := by
  classical
  obtain ⟨Cg,hCg,hG⟩ := gB_reg S T0 hc
  set κ1 := {i // i ∈ S} × Bool
  have cE : ∀ i,Continuous ((fun i => ⇑(TE i)) i) := fun i => (TE i).continuous
  have cO : ∀ i,Continuous ((fun i => ⇑(TO i)) i) := fun i => (TO i).continuous
  set A' : Unit ⊕ κ1 → Bool → SlabWave → ℝ :=
    Sum.elim (fun _ _ _ => (-(κ*τ))*1) (fun q s k => (σ*τ)*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) q s k) with hA'
  have hA : ∀ i s,Continuous (A' i s) := by
    rintro (u|q) s
    · exact continuous_const
    · exact continuous_const.mul (aB_cont S cE cO q s)
  obtain ⟨R,N,C,hC0,hP⟩ := p1_ten_U A' hA hζ (le_trans zero_le_one (le_max_left 1 Cg)) hCg
  refine ⟨R,N,C,hC0,fun t0 ht0 hb n hn M _ j Sm hSm r Z => ?_⟩
  set g' : Unit ⊕ κ1 → ℝ → ℝ := Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t0) with hg'
  have hpos : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ s k,0 ≤ ∑ i,g' i u*A' i s k := by
    intro u hu s k
    have hu' : u ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hq := gB_aB_q (ν:=ν) S c d t0 hu' (fun i k => (hT i).1 k) (fun i k => (hT i).2 k) s k
    have hbk := hb u hu.1 hu.2 (-sgnW s k)
    rw [hbe] at hbk
    simp only [Fintype.sum_sum_type,hg',hA',Sum.elim_inl,Sum.elim_inr]
    have e : ∑ x : κ1,gB S c d t0 x u*((σ*τ)*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k)=
        (σ*τ)*∑ x : κ1,gB S c d t0 x u*aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) x s k := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e,hq]
    simp only [Fintype.univ_unit,sum_singleton]
    nlinarith
  have L := hP g' (fun i u hu => (hG t0 ht0).2 i u hu) (fun i u hu v hv => (hG t0 ht0).1 i u hu v hv) hpos n hn M ‹_›
    j Sm hSm r Z
  have eq : quantSymC (n:=n) (M:=M) g' A'=(-(κ*τ)) • (1 : Matrix _ _ ℝ)+(σ*τ) •
      quantSymC (gB S c d t0) (aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i))) := by
    simp only [g',A']
    rw [quantSymC_sum,quantSymC_const,quantSymC_smulA]
  rw [eq,wLeg_add,wLeg_smul,wLeg_smul] at L
  linarith

end
end SlabHeat3D
