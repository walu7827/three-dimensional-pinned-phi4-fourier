import SlabHeat3D.M4RetFarW
import SlabHeat3D.M4TwoInsSlab

/-!
# M4, le:dir-return: one leg of the weighted return, open slab against the torus

le:gr-loc's mass step and the far/near split with a weight `S` inside the links
(`retW_diff`, `retW_eps`, `retW_leg`): the far columns by `retW_far`, the near layers through the
face band with the bound `2(a^2σ)^3`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The weighted return difference** with the same weight. -/
theorem retW_diff {A B : Matrix I I ℝ} {S E F : Matrix J J ℝ} {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a) (hS : ‖S‖ ≤ σ) (hE : ‖E‖ ≤ 1) (hF : ‖F‖ ≤ 1) :
    ‖kerM A (S*E)*Eᵀ-kerM B (S*F)*Fᵀ‖ ≤
      3*(a^2*σ)^2*(2*a*σ*‖A-B‖+a^2*σ*‖E-F‖)+(a^2*σ)^3*‖E-F‖ := by
  have hX : ‖S*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hY : ‖S*F‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hF (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hXY : ‖S*E-S*F‖ ≤ σ*‖E-F‖ := by
    rw [← Matrix.mul_sub]; exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hL : ‖lineM A (S*E)‖ ≤ a^2*σ := (line_norm _ _).trans (by gcongr)
  have hL' : ‖lineM B (S*F)‖ ≤ a^2*σ := (line_norm _ _).trans (by gcongr)
  have hld : ‖lineM A (S*E)-lineM B (S*F)‖ ≤ 2*a*σ*‖A-B‖+a^2*σ*‖E-F‖ := by
    refine (line_diff _ _ _ _).trans ?_
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hX (norm_nonneg (A-B))) hA (norm_nonneg _)
      (by positivity : 0 ≤ ‖A-B‖*σ)
    have h2 := mul_le_mul (mul_le_mul hB hXY (norm_nonneg _) ha) hA (norm_nonneg _) (by positivity : 0 ≤ a*(σ*‖E-F‖))
    have h3 := mul_le_mul (mul_le_mul hB hY (norm_nonneg _) ha) (le_refl ‖A-B‖) (norm_nonneg _) (by positivity : 0 ≤ a*σ)
    nlinarith
  have hk : ‖kerM A (S*E)-kerM B (S*F)‖ ≤ 3*(a^2*σ)^2*(2*a*σ*‖A-B‖+a^2*σ*‖E-F‖) := by
    rw [ker_sub]
    refine (sandwich_norm _).trans ((cube_diff _ _).trans ?_)
    have q : 0 ≤ a^2*σ := by positivity
    have := mul_le_mul hL hL' (norm_nonneg _) q
    have p : ‖lineM A (S*E)‖^2+‖lineM A (S*E)‖*‖lineM B (S*F)‖+‖lineM B (S*F)‖^2 ≤ 3*(a^2*σ)^2 := by
      nlinarith [norm_nonneg (lineM A (S*E)),norm_nonneg (lineM B (S*F))]
    rw [mul_comm (3*(a^2*σ)^2)]
    exact mul_le_mul hld p (by positivity) ((norm_nonneg _).trans hld)
  have hkB : ‖kerM B (S*F)‖ ≤ (a^2*σ)^3 := (ker_norm _ _).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2) hY (norm_nonneg _) (by positivity)) 3)
  have e : kerM A (S*E)*Eᵀ-kerM B (S*F)*Fᵀ=(kerM A (S*E)-kerM B (S*F))*Eᵀ+kerM B (S*F)*(Eᵀ-Fᵀ) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans ?_) ((Matrix.l2_opNorm_mul _ _).trans ?_))
  · rw [opn_tr]; exact (mul_le_of_le_one_right (norm_nonneg _) hE).trans hk
  · rw [← transpose_sub,opn_tr]; exact mul_le_mul hkB le_rfl (norm_nonneg _) (by positivity)

/-- The weighted mass-step constant. -/
def epsW (ν σ : ℝ) : ℝ := 3*((1/ν)^2*σ)^2*(2*(1/ν)*σ*(1/ν)^2+(1/ν)^2*σ)+((1/ν)^2*σ)^3

/-- **The weighted mass step.** -/
theorem retW_eps {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {σ : ℝ} (hσ : 0 ≤ σ) {S : Matrix J J ℝ}
    (hS : ‖S‖ ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    ‖kerM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (S*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
        (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
      kerM (freeRoot n M hν)⁻¹ (S*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ‖ ≤
      epsW ν σ*rootShiftC ν ε*(1+t) := by
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have h := retW_diff (a:=1/ν) (by positivity) hσ (hinv_norm hν hε hs)
    (hinv_norm (n:=n) (M:=M) hν le_rfl (zero_stiff hν)) hS
    (oneLeg_norm (hroot_symm hν zero_le_one hε hs) ht)
    (oneLeg_norm (hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)) ht)
  have h1 : ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹-
      (hartreeEnergyRoot n M hν zero_le_one le_rfl (zero_stiff hν))⁻¹‖ ≤ (1/ν)^2*rootShiftC ν ε :=
    hinv_diff_norm (n:=n) (M:=M) hν hε hs
  have h2 : ‖oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-
      oneLegMat (hartreeEnergyRoot n M hν zero_le_one le_rfl (zero_stiff hν)) t‖ ≤ rootShiftC ν ε*t :=
    oneLeg_diff_norm (n:=n) (M:=M) hν hε hs ht
  refine h.trans ?_
  have ha : 0 ≤ 1/ν := by positivity
  have hk2 : 0 ≤ ((1/ν)^2*σ)^2 := by positivity
  have hk3 : 0 ≤ ((1/ν)^2*σ)^3 := by positivity
  calc _ ≤ 3*((1/ν)^2*σ)^2*(2*(1/ν)*σ*((1/ν)^2*rootShiftC ν ε)+(1/ν)^2*σ*(rootShiftC ν ε*t))+
        ((1/ν)^2*σ)^3*(rootShiftC ν ε*t) := by gcongr
    _ ≤ _ := by
        have p1 : 0 ≤ 3*((1/ν)^2*σ)^2*(2*(1/ν)*σ*(1/ν)^2)*rootShiftC ν ε := by positivity
        have p2 : 0 ≤ (3*((1/ν)^2*σ)^2*((1/ν)^2*σ)+((1/ν)^2*σ)^3)*rootShiftC ν ε := by positivity
        unfold epsW
        nlinarith [mul_nonneg p1 ht]

/-- **One leg of the weighted return**, open slab with mass against the torus. -/
theorem retW_leg {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖S‖ ≤ σ → ‖S'‖ ≤ σ → (∀ r : ℕ,‖(S-S')*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ r' r : ℕ,r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ},0 ≤ t →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (kerM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (S*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
          (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
          kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ) i W‖ ≤
        (epsW ν σ*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖ := by
  obtain ⟨K,c,Q,hK,hc,hQ,hfar⟩ := retW_far hν hσ hQs hcs
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ S S' hS hS' hSf hSc ε hε hs t ht R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A := kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ
  set A₀ := kerM (freeRoot n M hν)⁻¹ (S*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ
  set Ap := kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ
  have hsplit := legOp_split (A-Ap) R i W
  have h6 : ∀ (B : Matrix (Site n M) (Site n M) ℝ) (S₁ E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖B‖ ≤ 1/ν → ‖S₁‖ ≤ σ → ‖E‖ ≤ 1 → ‖kerM B (S₁*E)*Eᵀ‖ ≤ ((1/ν)^2*σ)^3 := by
    intro B S₁ E hB hS₁ hE
    have hX : ‖S₁*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS₁ hE (norm_nonneg _) hσ).trans_eq (mul_one _))
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    refine (mul_le_of_le_one_right (norm_nonneg _) hE).trans ((ker_norm _ _).trans ?_)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2) hX (norm_nonneg _)
      (by positivity)) 3
  have hA := h6 _ _ _ (hinv_norm hν hε hs) hS (oneLeg_norm (hroot_symm hν zero_le_one hε hs) ht)
  have hAp := h6 _ _ _ (bare_inv_norm hν) hS' (perMat_norm hν t)
  have hD : ‖A-Ap‖ ≤ 2*((1/ν)^2*σ)^3 := (norm_sub_le _ _).trans (by linarith)
  have hF : ‖(A-Ap)*farP R‖ ≤ epsW ν σ*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R) := by
    have e : (A-Ap)*farP R=(A-A₀)*farP R+(A₀-Ap)*farP R := by rw [← Matrix.add_mul]; congr 1; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hfar n M S S' hS hS' hSf hSc ht R))
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (retW_eps hν hε hs hσ hS ht)
    rw [farP_eq]; exact farM_norm _ _
  refine hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hD (sum_nonneg fun _ _ => norm_nonneg _)))

theorem oneLeg_mcont (U : Matrix I I ℝ) : MCont fun t => oneLegMat U t := fun b c =>
  (flowMat_cont (energyDriftMatrix U)ᵀ b c).congr fun t => by dsimp only; rw [oneLeg_flowMat]

theorem retW_mcont (A : Matrix I I ℝ) (S : Matrix J J ℝ) {E : ℝ → Matrix J J ℝ} (hE : MCont E) :
    MCont fun t => kerM A (S*E t)*(E t)ᵀ := by
  have hl : MCont fun t => lineM A (S*E t) :=
    mcont_mul (mcont_mul (mcont_const _) (mcont_mul (mcont_const _) hE)) (mcont_const _)
  refine mcont_mul (mcont_mul (mcont_mul (mcont_const _) ?_) (mcont_const _)) (mcont_tr hE)
  exact mcont_had (mcont_had hl hl) hl

theorem mcont_continuous {α β : Type*} {A : ℝ → Matrix α β ℝ} (hA : MCont A) : Continuous A :=
  continuous_pi fun x => continuous_pi fun y => hA x y

/-- **The weighted return integrated over `0<t<T`.** -/
theorem retW_int {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖S‖ ≤ σ → ‖S'‖ ≤ σ → (∀ r : ℕ,‖(S-S')*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ r' r : ℕ,r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (∫ t in (0:ℝ)..T,(kerM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (S*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
          (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
          kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ)) i W‖ ≤
        T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖) := by
  obtain ⟨K,c,Q,hK,hc,hQ,h⟩ := retW_leg hν hσ hQs hcs
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ S S' hS hS' hSf hSc ε hε hs T hT R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hcont : Continuous fun t => kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ-
      kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ :=
    (mcont_continuous (retW_mcont _ S (oneLeg_mcont U))).sub
      (mcont_continuous (retW_mcont _ S' (perMat_mcont ν)))
  rw [← legAt_apply,← (legAt i W).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)]
  have hc0 : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  set C := (epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) T,‖legAt i W (kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ-
      kerM (bareRoot ν n M)⁻¹ (S'*perMat ν n M t)*(perMat ν n M t)ᵀ)‖ ≤ C := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    rw [legAt_apply]
    refine (h n M S S' hS hS' hSf hSc hε hs ht.1.le R i W).trans ?_
    have e1 : 1+t ≤ 1+T := by linarith [ht.2]
    have e2 : Real.exp (t*K) ≤ Real.exp (T*K) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hK)
    have e3 : 0 ≤ 1+t := by linarith [ht.1]
    have he : 0 ≤ epsW ν σ := by unfold epsW; positivity
    simp only [C]
    gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_nonneg hT] at this
  rw [mul_comm]; exact this

end
end SlabHeat3D
