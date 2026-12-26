import SlabHeat3D.M4SnLower
import SlabHeat3D.M4DirSnBd

/-!
# M4: the level inequality with the insertions of the test

`level_slab` is stated for insertions approximating `D_T` at its fixed cutoff `T` (its constants depend
on `T`), while the test uses the insertions at `T_*` (eq:gr-P with `T=T_*`, `H=T_*^{C_0}`).
`level_test`: from the level inequality with the `T`-insertion `\mathcal P` and the reading errors
`ρ,ρ'` of `\mathcal P,\mathcal P'` (`gr_shift_leg`), the same inequality holds with the `T_*`-insertion
`\mathcal P'`, half the margin, and the extra remainder `2b_0(7/4)^j‖Z‖(ρ+ρ')`, once
`2b_0\sqrt{7/4}(T_*^{-2}+T^{-2}+δ_T)\sqrt4\le ξ/2` (`ins_switch`, `level_ins_switch`). The weight
facts used are those of `level_slab`: `\mathcal S_n\ge0`, `‖\mathcal S_n‖\le7/4`,
`\mathcal S_s\ge1/2`, `‖\mathcal S_n-\mathcal S_s‖\le1/4`; then `7/4-\mathcal S_n\ge0`
(`psd_of_norm_le`) and `W_h(1)\le4N` (`bil_Sn_lower`, `wLeg_le_of_lower`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem psd_of_norm_le {S : Matrix J J ℝ} (hT : Sᵀ=S) {c : ℝ} (h : ‖S‖ ≤ c) : (c • (1 : Matrix J J ℝ)-S).PosSemidef := by
  have hT' : (c • (1 : Matrix J J ℝ)-S)ᵀ=c • (1 : Matrix J J ℝ)-S := by
    rw [transpose_sub,hT,transpose_smul,transpose_one]
  refine psd_of_bil hT' fun y => ?_
  rw [bil_sub,bil_smul,bil_one_eq]
  have h1 := bil_abs_le_opn S y
  have h2 : 0 ≤ ∑ a,y a^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right h h2
  linarith [(abs_le.1 h1).2]

/-- **The level inequality with the test insertions.** -/
theorem level_test {ν : ℝ} (hν : 0<ν) {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T T' δT : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (H H' : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (a' τ' : ι' → ℝ) (z' : ι' → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    (happ' : ∀ (s : Bool) (k : SlabWave),‖dT ν T' k s-∑ i,(a' i:ℂ)*Complex.exp (Complex.I*(τ' i*(waveSign s*om ν k)))*
      (fourier (z' i).1 k.2.1*fourier (z' i).2 k.2.2)‖ ≤ T'^(-2:ℝ))
    (hρ1' : ∃ ρ : ι' ≃ ι',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=(-(z' i).1,(z' i).2))
    (hρ2' : ∃ ρ : ι' ≃ ι',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=((z' i).1,-(z' i).2))
    (hdT : ∀ k s,‖dT ν T' k s-dT ν T k s‖ ≤ δT)
    {j : ℕ} (Z : Ten J j) {ρ ρ' : ℝ}
    (hr : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-
      cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z‖ ≤ ρ)
    (hr' : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H' a' τ' z' j Z-cSum (DT (n:=n) (M:=M) ν T') Z-
      cSum (eigMat (gdsym (n:=n) (M:=M) ν T' a' τ' z')) Z‖ ≤ ρ')
    {Sn Ss : Matrix J J ℝ} (hSnT : Snᵀ=Sn) (hSn : Sn.PosSemidef) (hSnn : ‖Sn‖ ≤ 7/4)
    (hSs : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (hd : ‖Sn-Ss‖ ≤ 1/4)
    {L Rise R b0 ξ : ℝ} (hb0 : 0 ≤ b0)
    (hlev : L+2*b0*inner ℝ (prodOp (fun _ => Sn) Z) (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z)+
      2*Rise ≤ -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+R)
    (hκ : 2*b0*(Real.sqrt (7/4)*(T'^(-2:ℝ)+T^(-2:ℝ)+δT)*Real.sqrt 4) ≤ ξ/2) :
    L+2*b0*inner ℝ (prodOp (fun _ => Sn) Z) (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H' a' τ' z' j Z)+
      2*Rise ≤ -(ξ/2)*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+(R+2*b0*((7/4:ℝ)^j*‖Z‖*(ρ+ρ'))) := by
  have hN := prodOp_psd (fun _ => hSn) Z
  have hW : ∀ h,wLeg Sn h 1 Z ≤ 4*inner ℝ (prodOp (fun _ => Sn) Z) Z := fun h => by
    have := wLeg_le_of_lower hSn (μ:=1/4) (by norm_num) (bil_Sn_lower hSs hd) h Z
    simpa using this
  have hsw := ins_switch hν hε hs hT hT' H H' a τ z a' τ' z' happ hρ1 hρ2 happ' hρ1' hρ2' hdT Z hr hr' hSn
    (by norm_num : (0:ℝ) ≤ 7/4) (by norm_num : (0:ℝ) ≤ 4) (psd_of_norm_le hSnT hSnn) hSnn hW
  have h1 : (L+2*Rise)+2*b0*inner ℝ (prodOp (fun _ => Sn) Z) (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z) ≤
      -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+R := by linarith
  have h2 := level_ins_switch h1 hsw hb0 hN (Nat.cast_nonneg j) hκ
  linarith

end SlabHeat3D

namespace SlabHeat3D
open Filter Topology EulerSum

/-- **The switching margin for a large fixed cutoff**: with `D` of `dT_tail`, eventually in `T`, for
every `T'\ge T`, `‖d^{T'}-d^T‖\le2D(1+T)^{-1/6}` and the condition of `level_test` holds. -/
theorem switch_margin {ν : ℝ} (p : 0<ν) {b0 ξ : ℝ} (hb0 : 0 ≤ b0) (hξ : 0<ξ) :
    ∀ᶠ T in atTop,0 ≤ T ∧ ∃ δT : ℝ,∀ T',T ≤ T' → (∀ k s,‖dT ν T' k s-dT ν T k s‖ ≤ δT) ∧
      2*b0*(Real.sqrt (7/4)*(T'^(-2:ℝ)+T^(-2:ℝ)+δT)*Real.sqrt 4) ≤ ξ/2 := by
  obtain ⟨D,hD,hd⟩ := dT_tail p
  set K := 2*b0*Real.sqrt (7/4)*Real.sqrt 4
  have hK : 0 ≤ K := by positivity
  have t1 : Tendsto (fun T : ℝ => T^(-2:ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have t2 : Tendsto (fun T : ℝ => (1+T)^(-(1:ℝ)/6)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y:=(1:ℝ)/6) (by norm_num)
    have h := this.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    refine h.congr fun T => ?_
    simp only [Function.comp_apply,id]; ring_nf
  have t3 : Tendsto (fun T : ℝ => K*(2*T^(-2:ℝ)+2*D*(1+T)^(-(1:ℝ)/6))) atTop (𝓝 0) := by
    have := ((t1.const_mul 2).add ((t2.const_mul (2*D)))).const_mul K
    simpa using this
  filter_upwards [t3.eventually (ge_mem_nhds (by linarith : (0:ℝ) < ξ/2)),eventually_ge_atTop 1] with T h1 hT1
  refine ⟨by linarith,2*D*(1+T)^(-(1:ℝ)/6),fun T' hT' => ⟨fun k s => ?_,?_⟩⟩
  · have a := hd T (by linarith) k s
    have b := hd T' (by linarith) k s
    have c : (1+T')^(-(1:ℝ)/6) ≤ (1+T)^(-(1:ℝ)/6) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    calc ‖dT ν T' k s-dT ν T k s‖=‖(dT ν T' k s-d206 ν k s)-(dT ν T k s-d206 ν k s)‖ := by ring_nf
      _ ≤ ‖dT ν T' k s-d206 ν k s‖+‖dT ν T k s-d206 ν k s‖ := norm_sub_le _ _
      _ ≤ D*(1+T')^(-(1:ℝ)/6)+D*(1+T)^(-(1:ℝ)/6) := add_le_add b a
      _ ≤ _ := by nlinarith
  · have c : T'^(-2:ℝ) ≤ T^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hT' (by norm_num)
    have e : 2*b0*(Real.sqrt (7/4)*(T'^(-2:ℝ)+T^(-2:ℝ)+2*D*(1+T)^(-(1:ℝ)/6))*Real.sqrt 4)=
        K*(T'^(-2:ℝ)+T^(-2:ℝ)+2*D*(1+T)^(-(1:ℝ)/6)) := by simp only [K]; ring
    rw [e]
    calc K*(T'^(-2:ℝ)+T^(-2:ℝ)+2*D*(1+T)^(-(1:ℝ)/6)) ≤ K*(2*T^(-2:ℝ)+2*D*(1+T)^(-(1:ℝ)/6)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ ≤ ξ/2 := h1

end SlabHeat3D
