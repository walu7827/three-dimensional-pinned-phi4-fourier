import SlabHeat3D.M4RetFar

/-!
# M4, le:gr-loc: the return at a fixed time, open slab against the torus, on one leg

`‖(K_ε(t)U_ε(t)^*-K_{per}(t)P(t)^*)_iW‖≤(c_νε(1+t)+Qe^{Kt}(1+t)e^{-cR})‖W‖+2ν^{-6}∑_{d(l)≤R}‖(E_l)_iW‖`:
the mass step (`ret_eps`), far columns by the exponential estimate (`ret_far`), near columns
by bounded entries (growing.tex le:gr-loc, "far columns by the exponential estimate, near
columns by bounded entries").
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ret_leg {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ},0 ≤ t →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (retM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)-
          retM (bareRoot ν n M)⁻¹ (perMat ν n M t)) i W‖ ≤
        ((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R))*‖W‖+
          2*(1/ν)^6*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖ := by
  obtain ⟨K,c,Q,hK,hc,hQ,hfar⟩ := ret_far hν
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ ε hε hs t ht R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A := retM U⁻¹ (oneLegMat U t)
  set A₀ := retM (freeRoot n M hν)⁻¹ (oneLegMat (freeRoot n M hν) t)
  set Ap := retM (bareRoot ν n M)⁻¹ (perMat ν n M t)
  have hsplit := legOp_split (A-Ap) R i W
  have ha : 0 ≤ 1/ν := by positivity
  have h6 : ∀ (B : Matrix (Site n M) (Site n M) ℝ) (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      ‖B‖ ≤ 1/ν → ‖E‖ ≤ 1 → ‖retM B E‖ ≤ (1/ν)^6 := by
    intro B E hB hE
    refine (ret_norm B E).trans ?_
    calc (‖B‖^2*‖E‖)^3*‖E‖ ≤ ((1/ν)^2*1)^3*1 := by gcongr
      _ = _ := by ring
  have hA := h6 _ _ (hinv_norm hν hε hs) (oneLeg_norm (hroot_symm hν zero_le_one hε hs) ht)
  have hAp := h6 _ _ (bare_inv_norm hν) (perMat_norm hν t)
  have hD : ‖A-Ap‖ ≤ 2*(1/ν)^6 := (norm_sub_le _ _).trans (by linarith)
  have hF : ‖(A-Ap)*farP R‖ ≤ (6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+t)+Q*Real.exp (t*K)*(1+t)*Real.exp (-c*R) := by
    have e : (A-Ap)*farP R=(A-A₀)*farP R+(A₀-Ap)*farP R := by rw [← Matrix.add_mul]; congr 1; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hfar n M ht R))
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (ret_eps hν hε hs ht)
    rw [farP_eq]; exact farM_norm _ _
  refine hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hD (sum_nonneg fun _ _ => norm_nonneg _)))

section bridge
variable {n M : ℕ} [NeZero M]

theorem srr_false (A : Matrix (Site n M) (Site n M) ℝ) :
    (siteReadingRow A false : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)=rowsF A := by
  ext i c; rcases c with c|c <;> simp [siteReadingRow,chartEntry,rowsF,energyPositionRow]

theorem srr_true (A : Matrix (Site n M) (Site n M) ℝ) :
    (siteReadingRow A true : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)=momT := by
  ext i c; rcases c with c|c
  · simp [siteReadingRow,chartEntry,momT]
  · by_cases h : i=c
    · subst h; simp [siteReadingRow,chartEntry,momT]
    · simp [siteReadingRow,chartEntry,momT,h,Ne.symm h]

theorem line205_eq (A : Matrix (Site n M) (Site n M) ℝ) (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    line205 A E=lineM A E := by
  unfold line205 lineM; rw [srr_false]

theorem kernel205_true (A : Matrix (Site n M) (Site n M) ℝ) (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    kernel205 A E true=kerM A E := by
  unfold kernel205 kerM cubeM; rw [srr_true,line205_eq]

/-- The open-slab return of the paper is `retM U^{-1} U(t)`. -/
theorem ret_open_eq (A : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) :
    returnMatrix203 A t=retM A⁻¹ (oneLegMat A t) := by
  unfold returnMatrix203 retM; rw [kernel_eq205,kernel205_true]; rfl

/-- The periodic return is `retM K_per^{-1/2} P(t)`. -/
theorem ret_per_eq {ν : ℝ} (hν : 0<ν) (t : ℝ) :
    periodicReturn205 (n:=n) (M:=M) ν t=retM (bareRoot ν n M)⁻¹ (perMat ν n M t) := by
  unfold periodicReturn205 periodicKernel205 retM
  have h := rot_transpose (n:=n) (M:=M) hν t
  rw [kernel205_true,h,← transpose_transpose (bareRotation (n:=n) (M:=M) ν t),h]

end bridge

end

end SlabHeat3D.EulerSum
