import SlabHeat3D.M4LocCoarse
import SlabHeat3D.M4RecF
import SlabHeat3D.M4LamLower

/-!
# M4: le:gr-sum on the slab with le:gr-loc supplied under the coarse input

`gr_sum_slab_coarse` is `gr_sum_slab` with its hypotheses `hloc` and `hins` (the third and fourth lines
of le:gr-loc) discharged by `loc_coarse` and `ins_coarse2` at the summed rescaled tensors `Ẑ_i`,
given the coarse input `‖Ẑ_i‖+√n‖𝖢Ẑ_i‖≤F_i` (e.g. `scSum_F`). The two relative errors are merged
into `δ_T=D_*(1+T)^{-1/6}` (`⟨Z,ΛZ⟩≥0`); the remainders are
`η_L=locErr(F_i)` and `η_I=b_0F_i·shiftErr(F_i)`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **le:gr-sum on the slab, with le:gr-loc under the coarse input.** -/
theorem gr_sum_slab_coarse {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q κ τ₀ Q' Ds : ℝ,0 ≤ Ds ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
    ∀ (dd : SlabCoord (Site n M)) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ},0 ≤ H → 0 ≤ τmax → (∀ ν',0 ≤ H+τ ν') → (∀ ν',τ ν' ≤ τmax) →
    ∀ (χ : ℝ → ℝ),Continuous χ → ∀ (G : Ten (SlabCoord (Site n M)) 2),SlotSymmetric G.ofLp → ∀ (P m : ℕ)
    {C Lχ Cχ Tst B T : ℝ},b0=n*ε^2 → (∀ i,0 ≤ sc i) → 0<C → 0 ≤ T →
    Ds*(1+T)^(-(1:ℝ)/6)<1 → (∀ i ≤ m,1/2 ≤ ((1-Ds*(1+T)^(-(1:ℝ)/6))/(1+Ds*(1+T)^(-(1:ℝ)/6)))^i) →
    n*B+(P:ℝ)*(H+τmax) ≤ Tst →
    (∀ u ∈ Icc (0:ℝ) Tst,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) →
    0 ≤ Lχ → (∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) → (∀ u ∈ Icc 0 B,|χ u| ≤ Cχ) →
    ∀ (η : ℝ → ℝ),Continuous η → (∀ r,0 ≤ η r) →
    ∀ (e : ℕ → ℕ → ℝ → ℝ) {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {δl : ℝ},0<δl →
    (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
    ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → (∀ i,|τ i| ≤ H) →
    ∀ (Fs : ℕ → ℝ),
    (∀ r ∈ Icc 0 B,∀ i ≤ m,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
        (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)‖ ≤ Fs i) →
    (∀ r ∈ Icc 0 B,∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (2*i+3)
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) (i+1) l r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) :
          Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))))
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i l r)‖ ≤ e i l r) →
    (∀ r ∈ Icc 0 B,∀ i < m,b0*locErr ν ε K c Q T R N (2*i+4) n δl (Fs i)+
      facW i*(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖*
      ∑ l ∈ range (P+1),e i l r) ≤ η r) →
    (∀ i ≤ m,∀ r ∈ Icc 0 B,b0*(Fs i*shiftErr ν ε κ τ₀ Q' T H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i)) ≤ η r) →
    (∀ r ∈ Icc 0 B,abs (χ r)*srcSmall ν C G b0 r Lχ Cχ P (∑ ν',|a ν'|) ≤ η r) →
    (∀ r ∈ Icc 0 B,∀ i ≤ m,
      |b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)
        (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*i+4)
          (scRec hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i P r))| ≤ η r) →
    0 ≤ B →
    (    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),
      (‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖^2+
        2*sc i*∫ u in (0)..r,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2) ≤
      4*((2*‖G‖*(abs b0*srcK ν C G*13))*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η u)) ∧
    ∀ i,1 ≤ i → i ≤ m → sc i*(∫ u in (0)..B,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2)+
      (1-(Ds*(1+T)^(-(1:ℝ)/6)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u))) ≤
      (1+(Ds*(1+T)^(-(1:ℝ)/6)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η u := by
  obtain ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,hL⟩ := loc_coarse hν
  obtain ⟨κ,τ₀,Q',D',cl',hκ,hτ₀,hQ',hD',hcl',hI⟩ := ins_coarse2 hν
  refine ⟨K,c,Q,κ,τ₀,Q',max (D/cl) (D'/cl'),le_max_of_le_left (div_nonneg hD hcl.le),?_⟩
  intro n M _ ε hε hs hn dd b0 H sc ι _ a τ z τmax hH hτmax hτ hτ' χ hχ G hG P m C Lχ Cχ Tst B T hb0 hsc hC hT
    hδ1 hw hTst decay hLχ hLip hCχ η hηc hη0 e N hN hM R δl hδl happ hr1 hr2 Bd hBd hτH Fs hFs hE hηr hηi hηs hlast hB
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  have hT6 : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have hLam : ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),0 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    obtain ⟨cl0,hcl0,hlam⟩ := lam_lower hν
    intro j Z
    exact (by positivity : (0:ℝ) ≤ cl0*j*‖Z‖^2).trans (hlam n M Z)
  have m1 : D*(1+T)^(-(1:ℝ)/6)/cl ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT6
  have m2 : D'*(1+T)^(-(1:ℝ)/6)/cl' ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT6
  refine gr_sum_slab hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P m hb0 hsc hC hT
    (mul_nonneg (le_max_of_le_left (div_nonneg hD hcl.le)) hT6) hδ1 hw hTst decay hLχ hLip hCχ η hηc hη0 e
    (fun i r => locErr ν ε K c Q T R N (2*i+4) n δl (Fs i))
    (fun i r => b0*(Fs i*shiftErr ν ε κ τ₀ Q' T H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i))) hE ?_ ?_ hηr
    (fun r hr i hi => hηi i hi r hr) hηs hlast hB
  · intro r hr i hi
    have h := hL n M hε hs hn hT hN hM R hδl _ (hFs r hr i hi.le)
    have hl := hLam (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)
    have h2 := mul_le_mul_of_nonneg_right (show 1+D*(1+T)^(-(1:ℝ)/6)/cl ≤ 1+max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) by linarith) hl
    dsimp only
    linarith
  · intro r hr i hi
    have h := hI n M hε hs hn hT a τ z happ hr1 hr2 hBd hH hτH R (2*i+4) hδl hb _ (hFs r hr i hi)
    have hl := mul_nonneg hb (hLam (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r))
    have : -(1-D'*(1+T)^(-(1:ℝ)/6)/cl') ≤ -(1-max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right this hl
    dsimp only
    linarith

end

end SlabHeat3D
