import SlabHeat3D.M4LayerCoarse
import SlabHeat3D.M4PerGenNorm
import SlabHeat3D.M4RiseSharp

/-!
# M4: the second and fourth lines of le:gr-loc under the coarse input

growing.tex, le:gr-loc: on coarse tensors, "`Re⟨Z,(T_ret)Z⟩≤(1+o(1))⟨Z,ΛZ⟩+`negligible" and
"`b_0Re⟨Z,𝒫Z⟩≤-(1-o(1))b_0⟨Z,ΛZ⟩+`negligible". `loc_coarse` and `ins_coarse2` take
`loc3_form` and `ins_form` with the layer bound of `layer_coarse` and `‖J_{[j]}Z‖≤j√(ν²+12)‖Z‖`
(`perGen_norm`); every error is then a function of `F≥‖Z‖+√n‖𝖢_jZ‖`.
-/

namespace SlabHeat3D
open Matrix Finset Function Tensor EulerSum
open scoped Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false

/-- The error of `loc_coarse`. -/
noncomputable def locErr (ν ε K c Q T : ℝ) (R N j n : ℕ) (δ F : ℝ) : ℝ :=
  F*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*F+
    2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F)))))+
  (cutErrT ν 0 N j F (j*Real.sqrt (ν^2+12)*F)+cutErrT ν T N j F (j*Real.sqrt (ν^2+12)*F))

/-- The error of `ins_coarse2` (before the factor `b_0‖Z‖`). -/
noncomputable def shiftErr (ν ε κ τ₀ Q T H Bd sA : ℝ) (R j n : ℕ) (δ F : ℝ) : ℝ :=
  j*sA*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*layerB ν ε n δ j F))+
    (j*(Bd+T^(-2:ℝ))*H*(j*Real.sqrt (ν^2+12)*F)+j*T^(-2:ℝ)*F)

theorem cutErrT_mono {ν : ℝ} (hν : 0<ν) {T : ℝ} (hT : 0 ≤ T) (N j : ℕ) {Z Z' JZ JZ' : ℝ} (hZ : 0 ≤ Z)
    (hJ : 0 ≤ JZ) (h1 : Z ≤ Z') (h2 : JZ ≤ JZ') : cutErrT ν T N j Z JZ ≤ cutErrT ν T N j Z' JZ' := by
  have hc : 0 ≤ cubeErr ν T N := by unfold cubeErr; positivity
  have : 0 ≤ JZ' := hJ.trans h2
  unfold cutErrT
  gcongr

/-- **le:gr-loc, third line, under the coarse input.** -/
theorem loc_coarse {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q D cl : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      0<n → ∀ {T : ℝ},0 ≤ T → ∀ {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {j : ℕ} {δ : ℝ},0<δ →
      ∀ (Z : Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      inner ℝ Z (cSum ((6:ℝ) • ∫ t in Set.Icc (0:ℝ) T,EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) Z) ≤
        (1+D*(1+T)^(-(1:ℝ)/6)/cl)*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z)+locErr ν ε K c Q T R N j n δ F := by
  obtain ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,h⟩ := loc3_form hν
  refine ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,fun n M _ ε hε hs hn T hT N hN hM R j δ hδ Z F hF => ?_⟩
  have h1 := h n M hε hs hT hN hM R Z (m:=layerB ν ε n δ j F) (fun i l => layer_coarse' hν hε hs hn hδ Z hF i l)
  have hz : ‖Z‖ ≤ F := by
    nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z),
      Real.sqrt_nonneg (n:ℝ)]
  have hF0 : 0 ≤ F := (norm_nonneg Z).trans hz
  have hJ := perGen_norm (n:=n) (M:=M) hν Z
  have hJ' : ‖cSum (perGen ν n M) Z‖ ≤ j*Real.sqrt (ν^2+12)*F :=
    hJ.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hc0 := cutErrT_mono hν le_rfl N j (norm_nonneg _) (norm_nonneg _) hz hJ'
  have hcT := cutErrT_mono hν hT N j (norm_nonneg _) (norm_nonneg _) hz hJ'
  have hB : 0 ≤ layerB ν ε n δ j F := Real.sqrt_nonneg _
  have hcs : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hm : ‖Z‖*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖Z‖+
      2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F))))) ≤
      F*(j*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*F+
      2*(1/ν)^6*((2*R+2)*layerB ν ε n δ j F))))) := by
    gcongr
  unfold locErr
  linarith

/-- **le:gr-loc, fourth line, under the coarse input.** -/
theorem ins_coarse2 {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q D cl : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0<cl ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      0<n → ∀ {T : ℝ},0 ≤ T → ∀ {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τ i| ≤ H) →
      ∀ (R j : ℕ) {δ : ℝ},0<δ → ∀ {b0 : ℝ},0 ≤ b0 → ∀ (Z : Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      b0*inner ℝ Z (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z) ≤
        -(1-D*(1+T)^(-(1:ℝ)/6)/cl)*(b0*inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z))+
          b0*(F*shiftErr ν ε κ τ₀ Q T H Bd (∑ i,|a i|) R j n δ F) := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,h⟩ := gr_shift_second hν
  obtain ⟨D,cl,hD,hcl,hi⟩ := ins_form hν
  refine ⟨κ,τ₀,Q,D,cl,hκ,hτ₀,hQ,hD,hcl,fun n M _ ε hε hs hn T hT ι _ a τ z happ hr1 hr2 Bd hBd H hH hτ R j δ hδ b0 hb Z F hF => ?_⟩
  have h1 := h n M hε hs hT a τ z happ hr1 hr2 hBd hH hτ R j Z (m:=layerB ν ε n δ j F)
    (fun k l => layer_coarse' hν hε hs hn hδ Z hF k l)
  have h2 := hi n M hT hb Z (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z)
  have hz : ‖Z‖ ≤ F := by
    nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z),
      Real.sqrt_nonneg (n:ℝ)]
  have hJ := perGen_norm (n:=n) (M:=M) hν Z
  have hJ' : ‖cSum (perGen ν n M) Z‖ ≤ j*Real.sqrt (ν^2+12)*F :=
    hJ.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd (0,0,0) true)
  have hT2 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  have hB : 0 ≤ layerB ν ε n δ j F := Real.sqrt_nonneg _
  have hcs : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hsh : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
      shiftErr ν ε κ τ₀ Q T H Bd (∑ i,|a i|) R j n δ F := by
    refine h1.trans ?_
    unfold shiftErr
    have hsA : 0 ≤ ∑ i,|a i| := sum_nonneg fun i _ => abs_nonneg _
    gcongr
  have hS0 : 0 ≤ shiftErr ν ε κ τ₀ Q T H Bd (∑ i,|a i|) R j n δ F := (norm_nonneg _).trans hsh
  have : ‖Z‖*‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z‖ ≤
      F*shiftErr ν ε κ τ₀ Q T H Bd (∑ i,|a i|) R j n δ F := mul_le_mul hz hsh (norm_nonneg _) ((norm_nonneg _).trans hz)
  have := mul_le_mul_of_nonneg_left this hb
  linarith

end SlabHeat3D
