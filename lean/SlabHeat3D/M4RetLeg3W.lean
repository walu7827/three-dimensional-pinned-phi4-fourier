import SlabHeat3D.M4RetFar3

/-!
# M4, le:dir-return: one leg of the weighted three-link return, open slab against the torus

The mass step, the far/near split and the integral over `0<t<T` of `M4RetLegW` for three links
with different weights (`retW3_diff`, `retW3_eps`, `retW3_leg`, `retW3_int`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The weighted three-link return difference** with the same weights. -/
theorem retW3_diff {A B : Matrix I I ℝ} {S : Fin 3 → Matrix J J ℝ} {E F : Matrix J J ℝ} {a σ : ℝ} (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a) (hS : ∀ l,‖S l‖ ≤ σ) (hE : ‖E‖ ≤ 1) (hF : ‖F‖ ≤ 1) :
    ‖kerM3 A (fun l => S l*E)*Eᵀ-kerM3 B (fun l => S l*F)*Fᵀ‖ ≤
      3*(a^2*σ)^2*(2*a*σ*‖A-B‖+a^2*σ*‖E-F‖)+(a^2*σ)^3*‖E-F‖ := by
  have hX : ∀ l,‖S l*E‖ ≤ σ := fun l =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hS l) hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hY : ∀ l,‖S l*F‖ ≤ σ := fun l =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hS l) hF (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hld : ∀ l,‖lineM A (S l*E)-lineM B (S l*F)‖ ≤ 2*a*σ*‖A-B‖+a^2*σ*‖E-F‖ := by
    intro l
    have hXY : ‖S l*E-S l*F‖ ≤ σ*‖E-F‖ := by
      rw [← Matrix.mul_sub]; exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hS l) (norm_nonneg _))
    refine (line_diff _ _ _ _).trans ?_
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hX l) (norm_nonneg (A-B))) hA (norm_nonneg _)
      (by positivity : 0 ≤ ‖A-B‖*σ)
    have h2 := mul_le_mul (mul_le_mul hB hXY (norm_nonneg _) ha) hA (norm_nonneg _) (by positivity : 0 ≤ a*(σ*‖E-F‖))
    have h3 := mul_le_mul (mul_le_mul hB (hY l) (norm_nonneg _) ha) (le_refl ‖A-B‖) (norm_nonneg _) (by positivity : 0 ≤ a*σ)
    nlinarith
  have hL : ∀ l,‖lineM A (S l*E)‖ ≤ a^2*σ := fun l => (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) (hX l) (norm_nonneg _) (by positivity))
  have hL' : ∀ l,‖lineM B (S l*F)‖ ≤ a^2*σ := fun l => (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2) (hY l) (norm_nonneg _) (by positivity))
  have q : 0 ≤ a^2*σ := by positivity
  set D := 2*a*σ*‖A-B‖+a^2*σ*‖E-F‖
  have hD : 0 ≤ D := (norm_nonneg _).trans (hld 0)
  have hk : ‖kerM3 A (fun l => S l*E)-kerM3 B (fun l => S l*F)‖ ≤ 3*(a^2*σ)^2*D := by
    rw [kerM3,kerM3,← Matrix.sub_mul,← Matrix.mul_sub]
    refine (sandwich_norm _).trans ?_
    rw [cube3_sub]
    have t0 := (had3_norm (lineM A (S 0*E)-lineM B (S 0*F)) (lineM A (S 1*E)) (lineM A (S 2*E))).trans
      (mul_le_mul (mul_le_mul (hld 0) (hL 1) (norm_nonneg _) hD) (hL 2) (norm_nonneg _) (by positivity))
    have t1 := (had3_norm (lineM B (S 0*F)) (lineM A (S 1*E)-lineM B (S 1*F)) (lineM A (S 2*E))).trans
      (mul_le_mul (mul_le_mul (hL' 0) (hld 1) (norm_nonneg _) q) (hL 2) (norm_nonneg _) (by positivity))
    have t2 := (had3_norm (lineM B (S 0*F)) (lineM B (S 1*F)) (lineM A (S 2*E)-lineM B (S 2*F))).trans
      (mul_le_mul (mul_le_mul (hL' 0) (hL' 1) (norm_nonneg _) q) (hld 2) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t0 t1)) t2).trans (le_of_eq ?_))
    ring
  have hkB : ‖kerM3 B (fun l => S l*F)‖ ≤ (a^2*σ)^3 := kerM3_norm _ _ hB hσ hY
  have e : kerM3 A (fun l => S l*E)*Eᵀ-kerM3 B (fun l => S l*F)*Fᵀ=
      (kerM3 A (fun l => S l*E)-kerM3 B (fun l => S l*F))*Eᵀ+kerM3 B (fun l => S l*F)*(Eᵀ-Fᵀ) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans ?_) ((Matrix.l2_opNorm_mul _ _).trans ?_))
  · rw [opn_tr]; exact (mul_le_of_le_one_right (norm_nonneg _) hE).trans hk
  · rw [← transpose_sub,opn_tr]; exact mul_le_mul hkB le_rfl (norm_nonneg _) (by positivity)

/-- **The weighted mass step**, three links. -/
theorem retW3_eps {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {σ : ℝ} (hσ : 0 ≤ σ) {S : Fin 3 → Matrix J J ℝ}
    (hS : ∀ l,‖S l‖ ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    ‖kerM3 (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (fun l => S l*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
        (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
      kerM3 (freeRoot n M hν)⁻¹ (fun l => S l*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ‖ ≤
      epsW ν σ*rootShiftC ν ε*(1+t) := by
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have h := retW3_diff (a:=1/ν) (by positivity) hσ (hinv_norm hν hε hs)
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

/-- **One leg of the weighted three-link return**, open slab with mass against the torus. -/
theorem retW3_leg {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Fin 3 → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      (∀ l,‖S l‖ ≤ σ) → (∀ l,‖S' l‖ ≤ σ) → (∀ l (r : ℕ),‖(S l-S' l)*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ l (r' r : ℕ),r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S l*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ},0 ≤ t →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (kerM3 (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (fun l => S l*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
          (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
          kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ) i W‖ ≤
        (epsW ν σ*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖ := by
  obtain ⟨K,c,Q,hK,hc,hQ,hfar⟩ := retW3_far hν hσ hQs hcs
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ S S' hS hS' hSf hSc ε hε hs t ht R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A := kerM3 U⁻¹ (fun l => S l*oneLegMat U t)*(oneLegMat U t)ᵀ
  set A₀ := kerM3 (freeRoot n M hν)⁻¹ (fun l => S l*oneLegMat (freeRoot n M hν) t)*(oneLegMat (freeRoot n M hν) t)ᵀ
  set Ap := kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ
  have hsplit := legOp_split (A-Ap) R i W
  have h6 : ∀ (B : Matrix (Site n M) (Site n M) ℝ) (S₁ : Fin 3 → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
      (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖B‖ ≤ 1/ν → (∀ l,‖S₁ l‖ ≤ σ) → ‖E‖ ≤ 1 → ‖kerM3 B (fun l => S₁ l*E)*Eᵀ‖ ≤ ((1/ν)^2*σ)^3 := by
    intro B S₁ E hB hS₁ hE
    have hX : ∀ l,‖S₁ l*E‖ ≤ σ := fun l =>
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hS₁ l) hE (norm_nonneg _) hσ).trans_eq (mul_one _))
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    exact (mul_le_of_le_one_right (norm_nonneg _) hE).trans (kerM3_norm _ _ hB hσ hX)
  have hA := h6 _ _ _ (hinv_norm hν hε hs) hS (oneLeg_norm (hroot_symm hν zero_le_one hε hs) ht)
  have hAp := h6 _ _ _ (bare_inv_norm hν) hS' (perMat_norm hν t)
  have hD : ‖A-Ap‖ ≤ 2*((1/ν)^2*σ)^3 := (norm_sub_le _ _).trans (by linarith)
  have hF : ‖(A-Ap)*farP R‖ ≤ epsW ν σ*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R) := by
    have e : (A-Ap)*farP R=(A-A₀)*farP R+(A₀-Ap)*farP R := by rw [← Matrix.add_mul]; congr 1; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hfar n M S S' hS hS' hSf hSc ht R))
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (retW3_eps hν hε hs hσ hS ht)
    rw [farP_eq]; exact farM_norm _ _
  refine hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hD (sum_nonneg fun _ _ => norm_nonneg _)))

theorem retW3_mcont (A : Matrix I I ℝ) (S : Fin 3 → Matrix J J ℝ) {E : ℝ → Matrix J J ℝ} (hE : MCont E) :
    MCont fun t => kerM3 A (fun l => S l*E t)*(E t)ᵀ := by
  have hl : ∀ l,MCont fun t => lineM A (S l*E t) := fun l =>
    mcont_mul (mcont_mul (mcont_const _) (mcont_mul (mcont_const _) hE)) (mcont_const _)
  refine mcont_mul (mcont_mul (mcont_mul (mcont_const _) ?_) (mcont_const _)) (mcont_tr hE)
  exact mcont_had (mcont_had (hl 0) (hl 1)) (hl 2)

/-- **The weighted three-link return integrated over `0<t<T`.** -/
theorem retW3_int {ν : ℝ} (hν : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (S S' : Fin 3 → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      (∀ l,‖S l‖ ≤ σ) → (∀ l,‖S' l‖ ≤ σ) → (∀ l (r : ℕ),‖(S l-S' l)*farP r‖ ≤ Qs*Real.exp (-cs*r)) →
      (∀ l (r' r : ℕ),r' ≤ r → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP r')*S l*farP r‖ ≤
        Qs*Real.exp (-cs*((r:ℝ)-r'))) → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (∫ t in (0:ℝ)..T,(kerM3 (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (fun l => S l*oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)*
          (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)ᵀ-
          kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ)) i W‖ ≤
        T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖) := by
  obtain ⟨K,c,Q,hK,hc,hQ,h⟩ := retW3_leg hν hσ hQs hcs
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ S S' hS hS' hSf hSc ε hε hs T hT R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hcont : Continuous fun t => kerM3 U⁻¹ (fun l => S l*oneLegMat U t)*(oneLegMat U t)ᵀ-
      kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ :=
    (mcont_continuous (retW3_mcont _ S (oneLeg_mcont U))).sub
      (mcont_continuous (retW3_mcont _ S' (perMat_mcont ν)))
  rw [← legAt_apply,← (legAt i W).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)]
  have hc0 : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  set C := (epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) T,‖legAt i W (kerM3 U⁻¹ (fun l => S l*oneLegMat U t)*(oneLegMat U t)ᵀ-
      kerM3 (bareRoot ν n M)⁻¹ (fun l => S' l*perMat ν n M t)*(perMat ν n M t)ᵀ)‖ ≤ C := by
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
