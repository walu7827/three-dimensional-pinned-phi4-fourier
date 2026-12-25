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

/-- **(P1) at an endpoint, on one leg vector.** If `κτ\leστb(t_0,x,k)` for `x∈[0,1]`, then on every leg
`(κτ-ζ)W_r(1)-CW_r(E_R)\leστW_r([b](t_0))`, with `R,N,C` uniform in `t_0∈[0,T_0]`. -/
theorem end_P1_leg (S : Finset ι) {TE TO : ι → C(SlabWave,ℝ)}
    (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (τ κ σ : ℝ) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ t0 ∈ Set.Icc 0 T0,(∀ x,0 ≤ x → x ≤ 1 → ∀ k,κ*τ ≤ σ*(τ*b t0 x k)) →
      ∀ n ≥ N,∀ M (_ : NeZero M) (y : SlabCoord (Site n M) → ℝ),
      (κ*τ-ζ)*∑ x,y x^2-C*bil (faceBand R) y y ≤
        (σ*τ)*bil (quantSymC (gB S c d t0) (aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i)))) y y := by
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
  obtain ⟨R,N,C,hC0,hP⟩ := p1_leg_U A' hA hζ (le_trans zero_le_one (le_max_left 1 Cg)) hCg
  refine ⟨R,N,C,hC0,fun t0 ht0 hb n hn M _ y => ?_⟩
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
  have L := hP g' (fun i u hu => (hG t0 ht0).2 i u hu) (fun i u hu v hv => (hG t0 ht0).1 i u hu v hv) hpos n hn M ‹_› y
  have eq : quantSymC (n:=n) (M:=M) g' A'=(-(κ*τ)) • (1 : Matrix _ _ ℝ)+(σ*τ) •
      quantSymC (gB S c d t0) (aB ν S (fun i => ⇑(TE i)) (fun i => ⇑(TO i))) := by
    simp only [g',A']
    rw [quantSymC_sum,quantSymC_const,quantSymC_smulA]
  rw [eq,bil_add,bil_smul,bil_smul,bil_one_sq] at L
  linarith

/-- **The weight at remaining time `0`, one leg.** For the eq:dir-S weight
`S=\mathrm{sym}(1+τ(A_b(0)-C_nH_b+E))` with `E\ge0`, and the endpoint symbol `1+τb(0)\ge1+κτ`:
`q|y|^2-y^TE_{\rm err}y\le y^TSy` with `q=1+κτ-ζ-τK_0(1/n+ε+δ)` and
`E_{\rm err}=CE_R+τK_f(1+1/δ)w_σ+τC_nH_b` (face band, face weight and the boundary form). This is the
hypothesis `hq` of `chain_step` at `t=0`. -/
theorem end_weight_lower (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι)
    {TE TO : ι → C(SlabWave,ℝ)} (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) (hT0 : 0 ≤ T0) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (A : ℝ) (R0 : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (hb0 : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,κ*τ ≤ τ*b 0 x k)
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ σ K0 Kf : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
    ∀ {δ : ℝ},0<δ → ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R0+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Cn : ℝ) (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),(∀ y,0 ≤ bil E y y) →
    ∀ y : SlabCoord (Site n M) → ℝ,
      (1+κ*τ-ζ-τ*(K0*(1/n+ε+δ)))*bil (1 : Matrix _ _ ℝ) y y-
        bil (C • faceBand R+(τ*(Kf*(1+1/δ))) • wdiag (faceWt σ)+(τ*Cn) • Hb) y y ≤
      bil ((1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))ᵀ)) y y := by
  obtain ⟨σ,K0,Kf,hσ,hK0,hKf,rd⟩ := symA_read p he0 he00 S T0 hc A R0 (fun i => ⇑(TE i)) (fun i => ⇑(TO i))
  obtain ⟨R,N,C,hC,hP⟩ := end_P1_leg S hT T0 hc hbe τ κ 1 hζ
  refine ⟨σ,K0,Kf,hσ,hK0,hKf,R,N,C,hC,fun {δ} hδ n hn M _ ε hε hs heε hR fE fO hf hfE hfO Cn Hb E hE y => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T0 := ⟨le_rfl,hT0⟩
  have r1 := rd hδ n M ε hε hs heε hR hf hfE hfO 0 h0 y
  have p1 := hP 0 h0 (fun x hx hx1 k => by rw [one_mul]; exact hb0 x hx hx1 k) n hn M ‹_› y
  have hE0 := hE y
  have w1 : wsum (fun _ => (1:ℝ)) y=∑ x,y x^2 := by simp [wsum,Fintype.sum_sum_type]
  rw [w1,wsum_bil] at r1
  rw [bil_symm_part]
  simp only [bil_add,bil_sub,bil_smul,bil_one_sq]
  have ab := (abs_le.mp r1).1
  have hn0 : (0:ℝ) ≤ 1/n := by positivity
  have hK : 0 ≤ K0*(1/n+ε+δ) := by positivity
  have hKf' : 0 ≤ Kf*(1+1/δ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ab hτ,mul_nonneg hτ hE0]

/-- **The weight at remaining time `T_0`, one leg.** With `1+τb(T_0)\le1-κτ`:
`y^TSy\le q|y|^2+y^TE_{\rm err}y`, `q=1-κτ+ζ+τK_0(1/n+ε+δ)`,
`E_{\rm err}=CE_R+τK_f(1+1/δ)w_σ-τC_nH_b+τE`. -/
theorem end_weight_upper (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι)
    {TE TO : ι → C(SlabWave,ℝ)} (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) (hT0 : 0 ≤ T0) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (A : ℝ) (R0 : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (hbT : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,τ*b T0 x k ≤ -(κ*τ))
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ σ K0 Kf : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
    ∀ {δ : ℝ},0<δ → ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R0+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Cn : ℝ) (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
    ∀ y : SlabCoord (Site n M) → ℝ,
      bil ((1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))ᵀ)) y y ≤
      (1-κ*τ+ζ+τ*(K0*(1/n+ε+δ)))*bil (1 : Matrix _ _ ℝ) y y+
        bil (C • faceBand R+(τ*(Kf*(1+1/δ))) • wdiag (faceWt σ)+(-(τ*Cn)) • Hb+τ • E) y y := by
  obtain ⟨σ,K0,Kf,hσ,hK0,hKf,rd⟩ := symA_read p he0 he00 S T0 hc A R0 (fun i => ⇑(TE i)) (fun i => ⇑(TO i))
  obtain ⟨R,N,C,hC,hP⟩ := end_P1_leg S hT T0 hc hbe τ κ (-1) hζ
  refine ⟨σ,K0,Kf,hσ,hK0,hKf,R,N,C,hC,fun {δ} hδ n hn M _ ε hε hs heε hR fE fO hf hfE hfO Cn Hb E y => ?_⟩
  have hT0' : T0 ∈ Set.Icc 0 T0 := ⟨hT0,le_rfl⟩
  have r1 := rd hδ n M ε hε hs heε hR hf hfE hfO T0 hT0' y
  have p1 := hP T0 hT0' (fun x hx hx1 k => by have := hbT x hx hx1 k; linarith) n hn M ‹_› y
  have w1 : wsum (fun _ => (1:ℝ)) y=∑ x,y x^2 := by simp [wsum,Fintype.sum_sum_type]
  rw [w1,wsum_bil] at r1
  rw [bil_symm_part]
  simp only [bil_add,bil_sub,bil_smul,bil_one_sq]
  have ab := (abs_le.mp r1).2
  have hn0 : (0:ℝ) ≤ 1/n := by positivity
  have hK : 0 ≤ K0*(1/n+ε+δ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ab hτ]

end
end SlabHeat3D
