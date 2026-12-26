import SlabHeat3D.M4RecLevelM
import SlabHeat3D.M4DescTestNegl
import SlabHeat3D.M4RiseSharp
import SlabHeat3D.M4RecF
import SlabHeat3D.M4RecF0

/-!
# M4: the sizes of the summed test tensors

The summed tensors `Z_i=\sum_{l\le P}Z_{i,l}` carry the bounds of `rec_slab_F` summed over `l`:
`‖Z_i(r)‖+\sqrt n‖\mathsf C_jZ_i(r)‖\le\sum_{l\le P}\mathrm{recF}_{i,l}` (`slab_sizes`). Along the
sequences, `recF` is at most one coarse size `Y` for all `i\le m`, `l\le P` (`recF_unif`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section

section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

include hν hε hs in
/-- **The sizes of the summed test tensors.** -/
theorem slab_sizes (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (G : Ten (SlabCoord (Site n M)) 2)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (m : ℕ) (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (P : ℕ) :
    ∀ i ≤ m,∀ r ∈ Icc 0 R,‖slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)‖ ≤
      ∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) (x00 n ν ε C R Xχ ‖G‖))
        (coarseB (riseK n ν ε C R) (b0*p*R) (x00 n ν ε C R Xχ' ‖G‖)) sc b0 p Xχ ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ i l := by
  intro i hi r hr
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hR⟩)
  have hXχ' : 0 ≤ Xχ' := (abs_nonneg _).trans (hX' 0 ⟨le_rfl,hR⟩)
  have hx0 : 0 ≤ x00 n ν ε C R Xχ ‖G‖ := by unfold x00; positivity
  have hx0' : 0 ≤ x00 n ν ε C R Xχ' ‖G‖ := by unfold x00; positivity
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hs0 0) hc hR hX decay
  have h00' := rec00_rise hν hε hs hn b0 H sc a τ z hχ' G (hs0 0) hc hR hX' decay
  have hF := rec_slab_F0_le hν hε hs m hn b0 H sc a τ z hχ hχ' h0 S0 hs0 hc hR hb0 hp hX hX' hP decay
    hx0 h00 hx0' h00'
  unfold slabSum
  rw [map_sum]
  have a1 := norm_sum_le (range (P+1)) fun l => recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r
  have a2 := norm_sum_le (range (P+1)) fun l =>
    cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
  have a3 := mul_le_mul_of_nonneg_left a2 (Real.sqrt_nonneg (n:ℝ))
  rw [mul_sum] at a3
  have a4 := sum_le_sum fun l (_ : l ∈ range (P+1)) => hF i hi l r hr
  rw [sum_add_distrib] at a4
  linarith
end

variable {nS : ℕ → ℕ}

/-- **One coarse size for all generator bounds of the test recursion.** -/
theorem recF_unif (hn : Tendsto nS atTop atTop) (ν : ℝ) {C1 C2 ℓ1 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hℓ : 0 ≤ ℓ1) (mS PS : ℕ → ℕ)
    (hmk : ∀ᶠ j in atTop,(mS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)))
    (hP : ∀ j,PS j ≤ Pstar (nS j))
    (εS BS CS pS XχS Xχ'S S0S GS Kr0S KscS : ℕ → ℝ) (scS : ℕ → ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1)
    (hB0 : ∀ j,0 ≤ BS j) (hp0 : ∀ j,0 ≤ pS j) (hp : Coarse nS pS)
    (hXχ0 : ∀ j,0 ≤ XχS j) (hXχ'0 : ∀ j,0 ≤ Xχ'S j) (hS00 : ∀ j,0 ≤ S0S j) (hG0 : ∀ j,0 ≤ GS j)
    (hXs : Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)))
    (hXs' : Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j)))
    (hXc : Coarse nS (fun j => XχS j*S0S j/Real.sqrt (nS j)))
    (hKr0 : ∀ j,0 ≤ Kr0S j)
    (hKr0e : ∀ᶠ j in atTop,Kr0S j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)))
    (hrise : ∀ᶠ j in atTop,∀ i ≤ mS j,riseK (nS j) ν (εS j) (CS j) (BS j) i ≤ Kr0S j)
    (hq : ∀ᶠ j in atTop,(nS j:ℝ)*εS j^2*pS j*BS j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))))
    (hsc : ∀ j i,i ≤ mS j → 0 ≤ scS j i ∧ scS j i ≤ KscS j) (hKsc : Coarse nS KscS) :
    ∃ YS : ℕ → ℝ,Coarse nS YS ∧ ∀ᶠ j in atTop,∀ i ≤ mS j,∀ l ≤ PS j,
      0 ≤ recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) ((nS j:ℝ)*εS j^2*pS j*BS j)
          (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j))) (coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) ((nS j:ℝ)*εS j^2*pS j*BS j)
          (x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j))) (scS j) ((nS j:ℝ)*εS j^2) (pS j) (XχS j) (S0S j) i l ∧
      recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) ((nS j:ℝ)*εS j^2*pS j*BS j)
          (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j))) (coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) ((nS j:ℝ)*εS j^2*pS j*BS j)
          (x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j))) (scS j) ((nS j:ℝ)*εS j^2) (pS j) (XχS j) (S0S j) i l ≤ YS j := by
  have hl8 : ∀ j,∀ l ≤ PS j,(l:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 := fun j l hl =>
    (Nat.cast_le.2 (hl.trans (hP j))).trans (Pstar_le' _)
  have hmS : Coarse nS (fun j => (mS j:ℝ)) :=
    ((Coarse.const hn C2).mul hn ((Coarse.const hn 1).add hn (coarse_k hn))).mono (by
      filter_upwards [hmk] with j h
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)]
      exact h)
  set b0S : ℕ → ℝ := fun j => (nS j:ℝ)*εS j^2 with hb0d
  have hb00 : ∀ j,0 ≤ b0S j := fun j => by simp only [b0S]; have := hε0 j; positivity
  have hb0c : Coarse nS b0S := (Coarse.const hn ℓ1).mono (Eventually.of_forall fun j => by
    rw [abs_of_nonneg (hb00 j),abs_of_nonneg hℓ]; exact hnε j)
  set E0 := 80*((C2+1)*(1+C1)) with hE0
  set EE : ℕ → ℝ := fun j => Real.exp (E0*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3)) with hEEd
  have hEE : Coarse nS EE := coarse_of_le_exp hn (C:=E0) (by positivity) (Eventually.of_forall fun j => by
      rw [abs_of_pos (Real.exp_pos _)])
  have hEE0 : ∀ j,0 ≤ EE j := fun j => (Real.exp_pos _).le
  have hq0 : ∀ j,0 ≤ b0S j*pS j*BS j := fun j => mul_nonneg (mul_nonneg (hb00 j) (hp0 j)) (hB0 j)
  set X : ℕ → ℕ → ℕ → ℝ := fun j => coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) (b0S j*pS j*BS j)
    (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)) with hXd
  set X' : ℕ → ℕ → ℕ → ℝ := fun j => coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) (b0S j*pS j*BS j)
    (x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j)) with hX'd
  set XS : ℕ → ℝ := fun j => EE j*x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) with hXSd
  set X'S : ℕ → ℝ := fun j => EE j*x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j) with hX'Sd
  have hsrc0 : ∀ j,0 ≤ x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) := fun j => by
    have := hXχ0 j; have := hG0 j; unfold x00; positivity
  have hsrc0' : ∀ j,0 ≤ x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j) := fun j => by
    have := hXχ'0 j; have := hG0 j; unfold x00; positivity
  have hX0 : ∀ j i l,0 ≤ X j i l := fun j => coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (hq0 j) (hsrc0 j)
  have hX'0 : ∀ j i l,0 ≤ X' j i l := fun j => coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (hq0 j) (hsrc0' j)
  have hXSc : Coarse nS XS := hEE.mul hn hXs
  have hX'Sc : Coarse nS X'S := hEE.mul hn hXs'
  have hXle : ∀ᶠ j in atTop,∀ i l : ℕ,i ≤ mS j → (l:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 →
      X j i l ≤ XS j ∧ X' j i l ≤ X'S j := by
    filter_upwards [hKr0e,hrise,hq,hmk] with j h1 h2 h3 h4 i l hi hl
    have hi' : (i:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := (Nat.cast_le.2 hi).trans h4
    have hk' : ∀ i' < i,0 ≤ riseK (nS j) ν (εS j) (CS j) (BS j) i' ∧ riseK (nS j) ν (εS j) (CS j) (BS j) i' ≤ Kr0S j :=
      fun i' hi'' => ⟨riseK_nonneg _ _ _ _ _ _,h2 i' (by omega)⟩
    exact ⟨(coarseB_le (hq0 j) (hsrc0 j) (hKr0 j) i l hk').trans
        (pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hsrc0 j) i l hi' hl),
      (coarseB_le (hq0 j) (hsrc0' j) (hKr0 j) i l hk').trans
        (pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hsrc0' j) i l hi' hl)⟩
  set Rc : ℕ → ℝ := fun j => raiseCost ν (2*mS j+3) with hRcd
  have hRc : Coarse nS Rc := coarse_raiseCost hn ν (dS := fun j => 2*mS j+3)
    (((hmS.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf)))
  refine ⟨fun j => XS j+(X'S j+KscS j*XS j+XχS j*S0S j/Real.sqrt (nS j)+Real.sqrt (b0S j)*Rc j*XS j+b0S j*pS j*XS j),
    hXSc.add hn ((((hX'Sc.add hn (hKsc.mul hn hXSc)).add hn hXc).add hn
      (((Coarse.sqrt' hn hb0c).mul hn hRc).mul hn hXSc)).add hn ((hb0c.mul hn hp).mul hn hXSc)),?_⟩
  filter_upwards [npos_eventually hn,hXle] with j h1 xl i hi l hl
  have n1 : 1 ≤ nS j := by exact_mod_cast h1
  have hs0 := hsc j i hi
  exact recF_le' n1 i l (hε0 j) (hb00 j) (hp0 j) (mul_nonneg (hXχ0 j) (hS00 j)) (Real.sqrt_nonneg _)
    ⟨hX0 j _ _,(xl i l hi (hl8 j l hl)).1⟩ ⟨hX'0 j _ _,(xl i l hi (hl8 j l hl)).2⟩
    (by rw [abs_of_nonneg hs0.1]; exact hs0.2)
    (fun _ => ⟨hX0 j _ _,(xl (i-1) l (by omega) (hl8 j l hl)).1⟩)
    (fun _ => ⟨hX0 j _ _,(xl i (l-1) hi (hl8 j _ ((Nat.sub_le _ _).trans hl))).1⟩)
    (fun _ => raiseCost_mono ν (by omega))

end
end SlabHeat3D
