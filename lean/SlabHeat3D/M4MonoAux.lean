import SlabHeat3D.M4TestRemNegl
import SlabHeat3D.M4Eta1
import SlabHeat3D.M4DescENegl
import SlabHeat3D.M4DescUnif

/-!
# M4: monotonicity of the remainder bounds in `a` and `b_0`

Along the sequence the weight data give `‖U^{-1}‖≤1/ν` and `b_0=nε_*^2\le ℓ+1`, while the
negligibility lemmas `negl_eta1` and `negl_testRem` take a fixed `a` and `b_0`. The bounds
`retGK`, `winB`, `eta1B` and `testRem` increase in both, so the fixed constants dominate.
-/

namespace SlabHeat3D
noncomputable section

theorem winB_mono (i : ℕ) {δ a a' σ c b0 b0' T' θ κe F : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (haa : a ≤ a')
    (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hb0 : 0 ≤ b0) (hbb : b0 ≤ b0') (hT : 0 ≤ T') :
    winB i δ a σ c b0 T' θ κe F ≤ winB i δ a' σ c b0' T' θ κe F := by
  unfold winB
  have r := retGK_mono_a i ha haa hσ zero_le_one
  have r0 : 0 ≤ retGK i a σ 1 := retGK_nonneg i ha hσ zero_le_one
  have s0 : 0 ≤ 6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*δ*c^(2*i+3)*F^2))+δ*retGK i a σ 1*F^2 := by positivity
  have s1 : 6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*δ*c^(2*i+3)*F^2))+δ*retGK i a σ 1*F^2 ≤
      6*(((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*δ*c^(2*i+3)*F^2))+δ*retGK i a' σ 1*F^2 := by gcongr
  have s2 := mul_le_mul hbb (mul_le_mul_of_nonneg_left s1 hT) (mul_nonneg hT s0) (hb0.trans hbb)
  linarith

theorem eta1B_mono (ν : ℝ) (i n : ℕ) {ε R1 δW a a' σ c b0 b0' T' θ κn F Ed : ℝ} (hδ : 0 ≤ δW) (ha : 0 ≤ a)
    (haa : a ≤ a') (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hb0 : 0 ≤ b0) (hbb : b0 ≤ b0') (hT : 0 ≤ T') :
    eta1B ν i n ε R1 δW a σ c b0 T' θ κn F Ed ≤ eta1B ν i n ε R1 δW a' σ c b0' T' θ κn F Ed := by
  unfold eta1B
  linarith [winB_mono i (θ:=θ) (κe:=κn) (F:=F) hδ ha haa hσ hc hb0 hbb hT]

theorem testRem_mono_b0 (ν : ℝ) (i n : ℕ) {ε τ K δ Cf D0 b0 b0' κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2
    Q2 T sa' H' T' F Fc Cp : ℝ} (hε : 0 ≤ ε) (hb0 : 0 ≤ b0) (hbb : b0 ≤ b0') (hκe : 0 ≤ κe) (hKC : 0 ≤ KC)
    (hsa : 0 ≤ sa) (hH : 0 ≤ H) (hBd : 0 ≤ Bd) (hQg : 0 ≤ Qg) (hBd1 : 0 ≤ Bd1) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2)
    (hT : 0 ≤ T) (hsa' : 0 ≤ sa') (hH' : 0 ≤ H') (hT' : 0 ≤ T') (hF0 : 0 ≤ F) (hCp0 : 0 ≤ Cp) (hν : 0<ν) :
    testRem ν i n ε τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T sa' H' T' F Fc Cp ≤
      testRem ν i n ε τ K δ Cf D0 b0' κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T sa' H' T' F Fc Cp := by
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have r0 : ∀ {sa H Q κ τ₀ Bd T : ℝ},0 ≤ sa → 0 ≤ Q → 0 ≤ H → 0 ≤ Bd → 0 ≤ T →
      0 ≤ testRho ν (2*i+4) n ε sa H Q κ τ₀ Bd T F Fc Cp := fun hsa hQ hH hBd hT => by
    unfold testRho
    exact rhoB_nonneg hsa hrS hQ hH hF0 (Real.sqrt_nonneg _) hBd hT hCp0 (Nat.cast_nonneg _)
  have g0 := r0 (κ:=κg) (τ₀:=τg) hsa hQg hH hBd hT
  have g2 := r0 (κ:=κ2) (τ₀:=τ2) hsa hQ2 hH hBd1 hT
  have g1 := r0 (κ:=κ1) (τ₀:=τ1) hsa hQ1 hH hBd1 hT
  have g1' := r0 (κ:=κ1) (τ₀:=τ1) hsa' hQ1 hH' hBd1 hT'
  have tt : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  unfold testRem levelRemB
  set ρg := testRho ν (2*i+4) n ε sa H Qg κg τg Bd T F Fc Cp
  set ρ2 := testRho ν (2*i+4) n ε sa H Q2 κ2 τ2 Bd1 T F Fc Cp
  set ρ1 := testRho ν (2*i+4) n ε sa H Q1 κ1 τ1 Bd1 T F Fc Cp
  set ρ1' := testRho ν (2*i+4) n ε sa' H' Q1 κ1 τ1 Bd1 T' F Fc Cp
  have P0 : 0 ≤ ((2*i+4:ℕ):ℝ)*Bd1*F+ρ2+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*F := by positivity
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
  have A1 : 0 ≤ (7/4:ℝ)^(2*i+4)*F*ρg+((2*i+4:ℕ):ℝ)*(κe/n)*(7/4:ℝ)^(2*i+3)*F*
      (((2*i+4:ℕ):ℝ)*Bd1*F+ρ2+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*F) := by positivity
  have A2 : 0 ≤ ((2*i+4:ℕ):ℝ)*(((2*i+4:ℕ):ℝ)*(7/4:ℝ)^(2*i+3)*(κe/n)*(6*KC)*F^2) := by positivity
  have A3 : 0 ≤ (7/4:ℝ)^(2*i+4)*F*(ρ1+ρ1') := by positivity
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) A1
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) A2
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) A3
  nlinarith

end
end SlabHeat3D
