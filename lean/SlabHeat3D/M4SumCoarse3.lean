import SlabHeat3D.M4SumCoarse2

/-!
# M4: le:gr-sum on the slab with the periodic commutator read on the summed tensors

growing.tex, le:gr-loc, fourth line: "`b_0Re⟨Z,𝒫Z⟩≤-(1-o(1))b_0⟨Z,ΛZ⟩+`negligible". In
`gr_shift_second` the shift error carries `j(B_d+T^{-2})H‖J_{[j]}Z‖+jT^{-2}‖Z‖`. `ins_coarse2`
bounded `‖J_{[j]}Z‖≤j\sqrt{ν^2+12}‖Z‖`, which is not small; on the summed tensors the commutator
with the periodic generator is small (`cper_le`), so `ins_coarse3` keeps `‖J_{[j]}Z‖≤J_b` as an
input (`shiftErr3`) and returns the term `jT^{-2}‖Z‖^2`, which `lam_lower` makes relative:
`b_0jT^{-2}‖Z‖^2\le(T^{-2}/c_0)b_0⟨Z,ΛZ⟩`. `gr_sum_slab_coarse3` is `gr_sum_slab_coarse2` with
this insertion input; the relative error gains `T^{-2}/c_0`, which is `T_*^{-2}` along the sequence.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The error of `ins_coarse3` (before the factor `b_0‖Z‖`), with `‖J_{[j]}Z‖\le J_b`. -/
def shiftErr3 (ν ε κ τ₀ Q H Bd sA : ℝ) (R j n : ℕ) (δ F Jb T : ℝ) : ℝ :=
  j*sA*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*layerB ν ε n δ j F))+
    j*(Bd+T^(-2:ℝ))*H*Jb

set_option maxHeartbeats 4000000 in
/-- **le:gr-loc, fourth line, on coarse tensors with the periodic commutator kept.** -/
theorem ins_coarse3 {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q D cl : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      0<n → ∀ {T : ℝ},0 ≤ T → ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τ i| ≤ H) →
      ∀ (R j : ℕ) {δ : ℝ},0<δ → ∀ {b0 : ℝ},0 ≤ b0 → ∀ (Z : Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ∀ {Jb : ℝ},‖cSum (perGen ν n M) Z‖ ≤ Jb →
      b0*inner ℝ Z (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z) ≤
        -(1-D*(1+T)^(-(1:ℝ)/6)/cl)*(b0*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))+
          b0*(F*shiftErr3 ν ε κ τ₀ Q H Bd (∑ i,|a i|) R j n δ F Jb T)+b0*(j*T^(-2:ℝ)*‖Z‖^2) := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,h⟩ := gr_shift_second hν
  obtain ⟨D,cl,hD,hcl,hi⟩ := ins_form hν
  refine ⟨κ,τ₀,Q,D,cl,hκ,hτ₀,hQ,hD,hcl,fun n M _ ε hε hs hn T hT ι _ a τ z happ hr1 hr2 Bd hBd H hH hτ R j δ hδ b0 hb Z F hF Jb hJb => ?_⟩
  have h1 := h n M hε hs hT a τ z happ hr1 hr2 hBd hH hτ R j Z (m:=layerB ν ε n δ j F)
    (fun k l => layer_coarse' hν hε hs hn hδ Z hF k l)
  have h2 := hi n M hT hb Z (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z)
  have hz : ‖Z‖ ≤ F := by
    nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z),
      Real.sqrt_nonneg (n:ℝ)]
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd (0,0,0) true)
  have hT2 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  have hB : 0 ≤ layerB ν ε n δ j F := Real.sqrt_nonneg _
  have hcs : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hsA : 0 ≤ ∑ i,|a i| := sum_nonneg fun i _ => abs_nonneg _
  set X := j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*‖Z‖+2*(2*R+2)*layerB ν ε n δ j F))+
    j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖ with hXd
  have hX0 : 0 ≤ X := by simp only [X]; positivity
  have hX : X ≤ shiftErr3 ν ε κ τ₀ Q H Bd (∑ i,|a i|) R j n δ F Jb T := by
    simp only [X]; unfold shiftErr3; gcongr
  have hsh : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
      X+j*T^(-2:ℝ)*‖Z‖ := by
    refine h1.trans (le_of_eq ?_); simp only [X]; ring
  have : ‖Z‖*‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
      F*shiftErr3 ν ε κ τ₀ Q H Bd (∑ i,|a i|) R j n δ F Jb T+j*T^(-2:ℝ)*‖Z‖^2 := by
    have a1 := mul_le_mul_of_nonneg_left hsh (norm_nonneg Z)
    have a2 : ‖Z‖*X ≤ F*shiftErr3 ν ε κ τ₀ Q H Bd (∑ i,|a i|) R j n δ F Jb T :=
      mul_le_mul hz hX hX0 ((norm_nonneg _).trans hz)
    nlinarith
  have := mul_le_mul_of_nonneg_left this hb
  nlinarith

/-- The error of `loc_coarse3`, with `‖J_{[j]}Z‖\le J_b`. -/
noncomputable def locErr3 (ν ε K c Q T : ℝ) (R N j n : ℕ) (δ F Jb : ℝ) : ℝ :=
  F*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*F+
    2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F)))))+(cutErrT ν 0 N j F Jb+cutErrT ν T N j F Jb)

/-- **le:gr-loc, third line, on coarse tensors with the periodic commutator kept.** -/
theorem loc_coarse3 {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q D cl : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      0<n → ∀ {T : ℝ},0 ≤ T → ∀ {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {j : ℕ} {δ : ℝ},0<δ →
      ∀ (Z : Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ∀ {Jb : ℝ},‖cSum (perGen ν n M) Z‖ ≤ Jb →
      inner ℝ Z (cSum ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z) ≤
        (1+D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+locErr3 ν ε K c Q T R N j n δ F Jb := by
  obtain ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,h⟩ := loc3_form hν
  refine ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,fun n M _ ε hε hs hn T hT N hN hM R j δ hδ Z F hF Jb hJb => ?_⟩
  have h1 := h n M hε hs hT hN hM R Z (m:=layerB ν ε n δ j F) (fun i l => layer_coarse' hν hε hs hn hδ Z hF i l)
  have hz : ‖Z‖ ≤ F := by
    nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z),
      Real.sqrt_nonneg (n:ℝ)]
  have hF0 : 0 ≤ F := (norm_nonneg Z).trans hz
  have hc0 := cutErrT_mono hν le_rfl N j (norm_nonneg _) (norm_nonneg _) hz hJb
  have hcT := cutErrT_mono hν hT N j (norm_nonneg _) (norm_nonneg _) hz hJb
  have hB : 0 ≤ layerB ν ε n δ j F := Real.sqrt_nonneg _
  have hcs : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hm : ‖Z‖*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
      2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F))))) ≤
      F*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*F+
      2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F))))) := by
    gcongr
  unfold locErr3
  linarith

set_option maxHeartbeats 8000000 in
/-- **le:gr-sum on the slab with two cuts**: the descent completed to `T_d` (`U_*` in
le:gr-identities), the insertion multiplier cut at `T` (`T_*`). -/
theorem gr_sum_slab_coarse3 {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q κ τ₀ Q' Ds cl0 : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q' ∧ 0 ≤ Ds ∧ 0<cl0 ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
    ∀ (dd : SlabCoord (Site n M)) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ},0 ≤ H → 0 ≤ τmax → (∀ ν',0 ≤ H+τ ν') → (∀ ν',τ ν' ≤ τmax) →
    ∀ (χ : ℝ → ℝ),Continuous χ → ∀ (G : Ten (SlabCoord (Site n M)) 2),SlotSymmetric G.ofLp → ∀ (P m : ℕ)
    {C Lχ Cχ Tst B T Td Kt : ℝ},b0=n*ε^2 → (∀ i,0 ≤ sc i) → 0<C → 0 ≤ T → T ≤ Td →
    (∫ t in T..Td,‖EulerSum.kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖) ≤ Kt →
    (Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)<1 → (∀ i ≤ m,1/2 ≤ ((1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))/(1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)))^i) →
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
    ∀ (Fs Jb : ℕ → ℝ),
    (∀ r ∈ Icc 0 B,∀ i ≤ m,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
        (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)‖ ≤ Fs i) →
    (∀ r ∈ Icc 0 B,∀ i ≤ m,‖cSum (j:=2*i+4) (perGen ν n M) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)‖ ≤ Jb i) →
    (∀ r ∈ Icc 0 B,∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (2*i+3)
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) (i+1) l r)+
        b0 • (∫ t in (0)..Td,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) :
          Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))))
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i l r)‖ ≤ e i l r) →
    (∀ r ∈ Icc 0 B,∀ i < m,b0*locErr3 ν ε K c Q T R N (2*i+4) n δl (Fs i) (Jb i)+
      facW i*(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖*
      ∑ l ∈ range (P+1),e i l r) ≤ η r) →
    (∀ i ≤ m,∀ r ∈ Icc 0 B,b0*(Fs i*shiftErr3 ν ε κ τ₀ Q' H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i) (Jb i) T) ≤ η r) →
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
      (1-((Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u))) ≤
      (1+((Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η u := by
  obtain ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,hL⟩ := loc_coarse3 hν
  obtain ⟨κ,τ₀,Q',D',cl',hκ,hτ₀,hQ',hD',hcl',hI⟩ := ins_coarse3 hν
  obtain ⟨cl0,hcl0,hlam⟩ := lam_lower hν
  refine ⟨K,c,Q,κ,τ₀,Q',max (D/cl) (D'/cl'),cl0,hK,hc,hQ,hκ,hτ₀,hQ',le_max_of_le_left (div_nonneg hD hcl.le),hcl0,?_⟩
  intro n M _ ε hε hs hn dd b0 H sc ι _ a τ z τmax hH hτmax hτ hτ' χ hχ G hG P m C Lχ Cχ Tst B T Td Kt hb0 hsc hC hT
    hTd hKt hδ1 hw hTst decay hLχ hLip hCχ η hηc hη0 e N hN hM R δl hδl happ hr1 hr2 Bd hBd hτH Fs Jb hFs hJb hE hηr hηi hηs
    hlast hB
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  have hT6 : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have hLam : ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),0 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    intro j Z
    exact (by positivity : (0:ℝ) ≤ cl0*j*‖Z‖^2).trans (hlam n M Z)
  have hKt0 : 0 ≤ Kt := (intervalIntegral.integral_nonneg hTd fun _ _ => norm_nonneg _).trans hKt
  have hδt : 0 ≤ 6*Kt/cl0 := by positivity
  have hT2 : 0 ≤ T^(-2:ℝ)/cl0 := div_nonneg (Real.rpow_nonneg hT _) hcl0.le
  have m1 : D*(1+T)^(-(1:ℝ)/6)/cl ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT6
  have m2 : D'*(1+T)^(-(1:ℝ)/6)/cl' ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT6
  have hu := forward_root_symmetric hν zero_le_one hε hs (n:=n) (M:=M)
  refine gr_sum_slab hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P m hb0 hsc hC (hT.trans hTd)
    (add_nonneg (add_nonneg (mul_nonneg (le_max_of_le_left (div_nonneg hD hcl.le)) hT6) hδt) hT2) hδ1 hw hTst decay hLχ hLip hCχ η hηc
    hη0 e (fun i r => locErr3 ν ε K c Q T R N (2*i+4) n δl (Fs i) (Jb i))
    (fun i r => b0*(Fs i*shiftErr3 ν ε κ τ₀ Q' H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i) (Jb i) T)) hE ?_ ?_ hηr
    (fun r hr i hi => hηi i hi r hr) hηs hlast hB
  · intro r hr i hi
    set W := scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r
    have h := hL n M hε hs hn hT hN hM R hδl _ (hFs r hr i hi.le) (hJb r hr i hi.le)
    have hl := hLam W
    have h2 := mul_le_mul_of_nonneg_right (show 1+D*(1+T)^(-(1:ℝ)/6)/cl ≤ 1+max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) by linarith) hl
    have ht := ret_tail_le hn hu hT hTd hKt W
    have hlw := hlam n M W
    have hj : (0:ℝ) < ((2*i+4:ℕ):ℝ) := by positivity
    have h3 : 6*((2*i+4:ℕ):ℝ)*Kt*‖W‖^2 ≤ 6*Kt/cl0*inner ℝ W (cSum (LamM (n:=n) (M:=M) ν) W) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hcl0]
      have := mul_le_mul_of_nonneg_left hlw (by positivity : (0:ℝ) ≤ 6*Kt)
      nlinarith
    have h4 := mul_nonneg (div_nonneg (Real.rpow_nonneg hT (-2:ℝ)) hcl0.le) hl
    dsimp only
    linarith
  · intro r hr i hi
    set W := scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r
    have h := hI n M hε hs hn hT a τ z happ hr1 hr2 hBd hH hτH R (2*i+4) hδl hb W (hFs r hr i hi) (hJb r hr i hi)
    have hl := mul_nonneg hb (hLam W)
    have : -(1-D'*(1+T)^(-(1:ℝ)/6)/cl') ≤ -(1-(max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right this hl
    have hlw := hlam n M W
    have h3 : b0*(((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖W‖^2) ≤ T^(-2:ℝ)/cl0*(b0*inner ℝ W (cSum (LamM (n:=n) (M:=M) ν) W)) := by
      have hT0 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
      have := mul_le_mul_of_nonneg_left hlw (mul_nonneg hb (div_nonneg hT0 hcl0.le))
      have e : b0*(((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖W‖^2)=b0*(T^(-2:ℝ)/cl0)*(cl0*((2*i+4:ℕ):ℝ)*‖W‖^2) := by
        field_simp
      rw [e]; nlinarith
    dsimp only
    linarith

end

end SlabHeat3D
