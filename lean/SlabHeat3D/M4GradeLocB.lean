import SlabHeat3D.M4GramPair
import SlabHeat3D.M4GradeLoc
import SlabHeat3D.M4GrShiftPer

/-!
# M4: the term `𝒫-B_loc` of a grade

growing.tex, le:gr-loc second line: in the test `φ`, `φ(𝒫_jZ-(B_loc)_{[j]}Z)` passes through
`D_T` (`grade_loc_split`): `‖𝒫_jZ-(D_T)_{[j]}Z‖` is the second bound of le:gr-shift
(`gr_shift_second`) and `φ((D_T-B_loc)_{[j]}Z)` the second line of le:gr-loc (`gr_loc_second`).
`grade_loc_bound` is their composition, with all the inputs of both.
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor EulerSum ProdBasis

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **`𝒫-B_loc` in the test.** -/
theorem grade_loc_bound (hν : 0<ν) :
    ∃ κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF : ℝ,0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ Qk ∧ 0<ck ∧
      0 ≤ K ∧ 0<c' ∧ 0 ≤ Q' ∧ 0 ≤ CH ∧ 0 ≤ κ' ∧ 0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T →
      ∀ {ι : Type} [Fintype ι] (a τs : ι → ℝ) (z : ι → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τs i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τs (ρ i)=τs i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τs (ρ i)=τs i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → ∀ {H : ℝ},0 ≤ H → (∀ i,|τs i| ≤ H) →
      ∀ {N : ℕ},2*N<n+1 → 2*N<M →
      ∀ (R : ℕ) {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ k l,‖legOp (layerP (M:=M) l) k Z‖ ≤ m) →
      ∀ (φ : Ten (SlabCoord (Site n M)) j →L[ℝ] ℝ) {cφ δ : ℝ},(∀ W,|φ W| ≤ cφ*‖W‖) →
      (∀ Y,|φ (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Y)| ≤ δ*‖Y‖) →
      0 ≤ δ → 0 ≤ cφ →
      let U := hartreeEnergyRoot n M hν zero_le_one hε hs
      let G := (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)
      let a' := 1/ν
      |φ (grP U H a τs z j Z-cSum (Bloc U T) Z)| ≤
        cφ*(j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*‖Z‖+2*(2*R+2)*m))+
          (j*(Bd+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+j*T^(-2:ℝ)*‖Z‖))+
        (cφ*(j*((3/ν+3*T)*cubeErr ν T N)*‖Z‖)+
        (j*(δ*(G*‖Z‖))+cφ*(j*(G*‖cSum (perGen ν n M) Z-cSum (energyDriftMatrix U)ᵀ Z‖+
            G*(cE*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*m)+rootShiftC ν ε*‖Z‖)+
            (cE*(CH*(1+T)*Real.exp (4*T*κ'))*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*(G*m))+rootShiftC ν ε*(G*‖Z‖))))+
          j*(cφ*(G*‖cSum (perGen ν n M) Z‖)))+
        cφ*(j*(6*(T*(((6*a'^7+4*a'^6)*rootShiftC ν ε*(1+T)+Q'*Real.exp (T*K)*(1+T)*Real.exp (-c'*R))*‖Z‖+
            2*a'^6*((2*R+2)*m)))+6*((A1*rootShiftC ν ε+Qk*Real.exp (-ck*R))*‖Z‖+A2*((2*R+2)*m))))) := by
  obtain ⟨κ,τ₀,Q,hκ,hτ₀,hQ,hsh⟩ := gr_shift_second hν
  obtain ⟨A1,A2,Qk,ck,K,c',Q',CH,κ',τ,cE,cF,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ',hτ,hcE,hcF,hloc⟩ := gr_loc_second hν
  refine ⟨κ,τ₀,Q,A1,A2,Qk,ck,K,c',Q',CH,κ',τ,cE,cF,hκ,hτ₀,hQ,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ',hτ,hcE,hcF,?_⟩
  intro n M _ ε hε hs T hT ι _ a τs z happ hρ1 hρ2 Bd hBd H hH hτs N hn hM R j Z m hm φ cφ δ hφ hw hδ hc U G a'
  have h1 := hsh n M hε hs hT a τs z happ hρ1 hρ2 hBd hH hτs R j Z hm
  have h2 := hloc n M hε hs hT hn hM R Z hm φ hφ hw hδ hc
  refine (grade_loc_split U (DT (n:=n) (M:=M) ν T) φ hφ (grP U H a τs z j) Z).trans (add_le_add ?_ h2)
  exact mul_le_mul_of_nonneg_left h1 hc

end SlabHeat3D
