import SlabHeat3D.M4GradeLocB
import SlabHeat3D.M4LocShiftNegl
import SlabHeat3D.M4TestEnergy3

/-!
# M4: the localization error of a middle grade, read on a coarse tensor

Read-back item 2, the localization input `B_1` of `grade_trial`: growing.tex le:gr-loc read through
the test functional, `|φ(𝒫_jZ-(B_T)_{[j]}Z)|` (`grade_loc_bound`). On a tensor with the coarse size
`‖Z‖+\sqrt n‖𝖢Z‖\le F` the layer readings are `\le` `layerB` (`layer_coarse'`) and the periodic generator
`‖𝒫er_{[j]}Z‖\le` `cperB` (`cper_le`). `loc_rd_slab`: the error is
`c_φ(\mathrm{locRdA}+jT^{-2}‖Z‖)+δ\,jGF`, where `locRdA` collects the terms that are negligible
along the sequence, `jT^{-2}‖Z‖` is kept with the true size of `Z` (it is only exponentially small
in `k`), and `δ` is the weak bound of le:gr-weak. The degree may be enlarged to any `j'\ge j`.
-/

namespace SlabHeat3D
open Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The negligible part of the localization error. -/
def locRdA (ν ε T : ℝ) (R N j n : ℕ) (H sa Bd F Jb mL κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF : ℝ) : ℝ :=
  let G := (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)
  let a := 1/ν
  (j*sa*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*mL))+j*(Bd+T^(-2:ℝ))*H*Jb)+
    j*((3/ν+3*T)*cubeErr ν T N)*F+
    j*(G*(Jb+F/Real.sqrt n)+G*(cE*Real.exp (-τ*R)*F+(2*R+2)*(cF*mL)+rootShiftC ν ε*F)+
      (cE*(CH*(1+T)*Real.exp (4*T*κ'))*Real.exp (-τ*R)*F+(2*R+2)*(cF*(G*mL))+rootShiftC ν ε*(G*F)))+
    j*(G*Jb)+
    (j*(6*(T*(((6*a^7+4*a^6)*rootShiftC ν ε*(1+T)+Q'*Real.exp (T*K)*(1+T)*Real.exp (-c'*R))*F+
      2*a^6*((2*R+2)*mL)))+6*((A1*rootShiftC ν ε+Qk*Real.exp (-ck*R))*F+A2*((2*R+2)*mL))))

set_option maxHeartbeats 4000000 in
/-- **The localization error of a middle grade, read on a coarse tensor.** -/
theorem loc_rd_slab {ν : ℝ} (hν : 0<ν) :
    ∃ κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF Ac : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ Qk ∧ 0<ck ∧
      0 ≤ K ∧ 0<c' ∧ 0 ≤ Q' ∧ 0 ≤ CH ∧ 0 ≤ κ' ∧ 0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧ 0 ≤ Ac ∧
      ∀ (n M : ℕ) [NeZero M],0<n → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T →
      ∀ {ι : Type} [Fintype ι] (a τs : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τs i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τs (ρ i)=τs i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τs (ρ i)=τs i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},0 ≤ Bd → (∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τs i| ≤ H) →
      ∀ {N : ℕ},2*N<n+1 → 2*N<M →
      ∀ (R : ℕ) {j j' : ℕ},j ≤ j' → ∀ (Z : Ten (SlabCoord (Site n M)) j) {F : ℝ},
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ∀ (φ : Ten (SlabCoord (Site n M)) j →L[ℝ] ℝ) {cφ δ : ℝ},(∀ W,|φ W| ≤ cφ*‖W‖) →
      (∀ Y,|φ (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Y)| ≤ δ*‖Y‖) →
      0 ≤ δ → 0 ≤ cφ →
      |φ (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τs z j Z-
          cSum (Bloc (hartreeEnergyRoot n M hν zero_le_one hε hs) T) Z)| ≤
        cφ*(locRdA ν ε T R N j' n H (∑ i,|a i|) Bd F (cperB ν n j' ε Ac F)
            (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j' F) κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF+
          j'*T^(-2:ℝ)*‖Z‖)+
        δ*(j'*((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*F) := by
  obtain ⟨κ,τ₀,Q,A1,A2,Qk,ck,K,c',Q',CH,κ',τ,cE,cF,hκ,hτ₀,hQ,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ',hτ,hcE,hcF,hloc⟩ :=
    grade_loc_bound hν
  obtain ⟨Ac,hAc,hcper⟩ := cper_le hν
  refine ⟨κ,τ₀,Q,A1,A2,Qk,ck,K,c',Q',CH,κ',τ,cE,cF,Ac,hκ,hτ₀,hQ,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ',hτ,hcE,hcF,hAc,
    fun n M _ hn ε hε hs T hT ι _ a τs z happ hr1 hr2 Bd hBd0 hBd H hH hτH N hN hM R j j' hjj Z F hF φ cφ δ hφ hφδ hδ0
      hcφ0 => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs with hU
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hδl : (0:ℝ)<(n:ℝ)^(-(1/8:ℝ)) := Real.rpow_pos_of_pos hnr _
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hZ0 : 0 ≤ ‖Z‖ := norm_nonneg _
  have hD0 : 0 ≤ ‖cSum (energyDriftMatrix U)ᵀ Z‖ := norm_nonneg _
  have hZF : ‖Z‖ ≤ F := by nlinarith [mul_nonneg hsn.le hD0]
  have hF0 : 0 ≤ F := hZ0.trans hZF
  have hDF : ‖cSum (energyDriftMatrix U)ᵀ Z‖ ≤ F/Real.sqrt n := by
    rw [le_div_iff₀ hsn]; nlinarith
  -- the layer readings and the periodic generator
  set mL := layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j' F with hmL
  have hm : ∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ mL := fun k l =>
    (layer_coarse' hν hε hs hn hδl Z hF k l).trans (layerB_mono_j hδl.le hrS hF0 hjj)
  have hmL0 : 0 ≤ mL := Real.sqrt_nonneg _
  set Jb := cperB ν n j' ε Ac F with hJb
  have hpg : ‖cSum (perGen ν n M) Z‖ ≤ Jb :=
    (hcper n M hn hε hs Z hδl hF).trans (cperB_mono_j hν hε hAc hF0 hjj)
  have hJb0 : 0 ≤ Jb := (norm_nonneg _).trans hpg
  have hpd : ‖cSum (perGen ν n M) Z-cSum (energyDriftMatrix U)ᵀ Z‖ ≤ Jb+F/Real.sqrt n :=
    (norm_sub_le _ _).trans (add_le_add hpg hDF)
  have hj : (j:ℝ) ≤ j' := by exact_mod_cast hjj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hsa : 0 ≤ ∑ i,|a i| := sum_nonneg fun _ _ => abs_nonneg _
  have hT2 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  have hcube : 0 ≤ cubeErr ν T N := by unfold cubeErr; positivity
  have h := hloc n M hε hs hT a τs z happ hr1 hr2 hBd hH hτH hN hM R Z hm φ hφ hφδ hδ0 hcφ0
  simp only at h
  refine h.trans ?_
  calc _ ≤ cφ*(j'*(∑ i,|a i|)*(j'*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*mL))+
          (j'*(Bd+T^(-2:ℝ))*H*Jb+j'*T^(-2:ℝ)*‖Z‖))+
        (cφ*(j'*((3/ν+3*T)*cubeErr ν T N)*F)+
        (j'*(δ*(((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*F))+cφ*(j'*(((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*(Jb+F/Real.sqrt n)+
            ((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*(cE*Real.exp (-τ*R)*F+(2*R+2)*(cF*mL)+rootShiftC ν ε*F)+
            (cE*(CH*(1+T)*Real.exp (4*T*κ'))*Real.exp (-τ*R)*F+(2*R+2)*(cF*(((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*mL))+
              rootShiftC ν ε*(((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*F))))+
          j'*(cφ*(((3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν))*Jb)))+
        cφ*(j'*(6*(T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q'*Real.exp (T*K)*(1+T)*Real.exp (-c'*R))*F+
            2*(1/ν)^6*((2*R+2)*mL)))+6*((A1*rootShiftC ν ε+Qk*Real.exp (-ck*R))*F+A2*((2*R+2)*mL))))) := by gcongr
    _ = _ := by unfold locRdA; ring

end
end SlabHeat3D
