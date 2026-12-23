import SlabHeat3D.M4RetOpen

/-!
# M4, le:gr-loc: sizes of the concrete factors and the mass step for `T_ret`

`‖U_ε^{-1}‖,‖K_per^{-1/2}‖≤1/ν`, `‖U(t)‖,‖perMat t‖≤1` (`t≥0`), and growing.tex le:gr-loc
"the mass difference costs `C(1+T)^Cε`": `‖K_ε(t)U_ε(t)^*-K_0(t)U_0(t)^*‖≤c_ν ε(1+t)` (`ret_eps`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FiniteMin
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

section
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
include hν hε hs

theorem hinv_norm : ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ ≤ 1/ν := by
  apply op192 (by positivity)
  intro x
  have := physical_energy_inverse_root_bound (n:=n) (M:=M) hν zero_le_one hε hs x
  simpa [mulVec,dotProduct,div_pow] using this

theorem hroot_diff_norm : ‖hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν‖ ≤ rootShiftC ν ε := by
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  refine opn_of_en _ hc fun v => ?_
  have h := root_shift_op (n:=n) (M:=M) hν hε hs v
  rw [← en_sq,← en_sq] at h
  have h2 : en v^2*rootShiftC ν ε^2=(rootShiftC ν ε*en v)^2 := by ring
  unfold rootShiftC at *
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans_eq (by ring))

theorem hinv_diff_norm :
    ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹-(freeRoot n M hν)⁻¹‖ ≤ (1/ν)^2*rootShiftC ν ε := by
  set A := hartreeEnergyRoot n M hν zero_le_one hε hs
  set B := freeRoot n M hν
  have hA := physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one hε hs
  have hB := physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hA1 : A⁻¹*A=1 := hA.1
  have hB2 : B*B⁻¹=1 := hB.2.1
  have e : A⁻¹*(B-A)*B⁻¹=A⁻¹-B⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hB2,Matrix.mul_one,hA1,Matrix.one_mul]
  rw [← e]
  have hBn : ‖B⁻¹‖ ≤ 1/ν := hinv_norm (n:=n) (M:=M) hν le_rfl (zero_stiff hν)
  have hd : ‖B-A‖ ≤ rootShiftC ν ε := by rw [norm_sub_rev]; exact hroot_diff_norm hν hε hs
  calc _ ≤ ‖A⁻¹*(B-A)‖*‖B⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A⁻¹‖*‖B-A‖*‖B⁻¹‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1/ν)*rootShiftC ν ε*(1/ν) :=
        mul_le_mul (mul_le_mul (hinv_norm hν hε hs) hd (norm_nonneg _) (by positivity)) hBn (norm_nonneg _)
          (by unfold rootShiftC; positivity)
    _ = _ := by ring

theorem oneLeg_diff_norm {t : ℝ} (ht : 0 ≤ t) :
    ‖oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-oneLegMat (freeRoot n M hν) t‖ ≤ rootShiftC ν ε*t := by
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  refine opn_of_en _ (by positivity) fun v => ?_
  rw [sub_mulVec,← oneLeg_mulVec,← oneLeg_mulVec]
  exact (eps_flow hν hε hs ht v).trans_eq (by ring)

end

theorem oneLeg_norm {U : Matrix I I ℝ} (hu : Uᵀ=U) {t : ℝ} (ht : 0 ≤ t) : ‖oneLegMat U t‖ ≤ 1 :=
  opn_of_en _ zero_le_one fun v => by
    rw [← oneLeg_mulVec,one_mul]; exact en_mflow_le _ _ (drift_dissip hu) fric_nonneg ht v

theorem perMat_norm {ν : ℝ} (hν : 0<ν) (t : ℝ) : ‖perMat ν n M t‖ ≤ 1 :=
  opn_of_en _ zero_le_one fun v => by rw [← per_mulVec,one_mul]; exact per_contract hν t v

theorem bare_inv_cfc {ν : ℝ} (hν : 0<ν) :
    (bareRoot ν n M)⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) (barePeriodic ν n M) := by
  have hP := bare_periodic_positive (n:=n) (M:=M) hν
  have h := hP.isHermitian.isSelfAdjoint
  have e2 : bareRoot ν n M=cfc Real.sqrt (barePeriodic ν n M) := by
    unfold bareRoot; rw [CFC.sqrt_eq_real_sqrt _ hP.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  have nz : ∀ x ∈ spectrum ℝ (barePeriodic ν n M),Real.sqrt x≠0 := fun x hx =>
    (Real.sqrt_pos_of_pos ((sq_pos_of_pos hν).trans_le (bare_periodic_spectrum hν hx).1)).ne'
  rw [Matrix.nonsing_inv_eq_ringInverse,e2,cfc_inv Real.sqrt _ nz Real.continuous_sqrt.continuousOn h]

theorem bare_inv_norm {ν : ℝ} (hν : 0<ν) : ‖(bareRoot ν n M)⁻¹‖ ≤ 1/ν := by
  have hP := bare_periodic_positive (n:=n) (M:=M) hν
  rw [bare_inv_cfc hν]
  refine cfc_norm_le hP.isHermitian.isSelfAdjoint _ ?_ (by positivity) fun x hx => ?_
  · refine ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun x hx => ?_
    exact (Real.sqrt_pos_of_pos ((sq_pos_of_pos hν).trans_le (bare_periodic_spectrum hν hx).1)).ne'
  · have h1 := (bare_periodic_spectrum hν hx).1
    have hs : ν ≤ Real.sqrt x := by
      rw [show ν=Real.sqrt (ν^2) by rw [Real.sqrt_sq hν.le]]; exact Real.sqrt_le_sqrt h1
    rw [abs_of_pos (inv_pos.mpr (hν.trans_le hs)),one_div]
    exact inv_anti₀ hν hs

/-- **The mass step** of le:gr-loc. -/
theorem ret_eps {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {t : ℝ} (ht : 0 ≤ t) :
    ‖retM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t)-
      retM (freeRoot n M hν)⁻¹ (oneLegMat (freeRoot n M hν) t)‖ ≤
      (6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+t) := by
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have h := ret_diff (a:=1/ν) (by positivity) (hinv_norm hν hε hs) (hinv_norm (n:=n) (M:=M) hν le_rfl (zero_stiff hν))
    (oneLeg_norm (hroot_symm hν zero_le_one hε hs) ht)
    (oneLeg_norm (hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)) ht)
  have h1 : ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹-
      (hartreeEnergyRoot n M hν zero_le_one le_rfl (zero_stiff hν))⁻¹‖ ≤ (1/ν)^2*rootShiftC ν ε :=
    hinv_diff_norm (n:=n) (M:=M) hν hε hs
  have h2 : ‖oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t-
      oneLegMat (hartreeEnergyRoot n M hν zero_le_one le_rfl (zero_stiff hν)) t‖ ≤ rootShiftC ν ε*t :=
    oneLeg_diff_norm (n:=n) (M:=M) hν hε hs ht
  refine h.trans ?_
  have t1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*(1/ν)^4*(2*(1/ν)) by positivity)
  have t2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*(1/ν)^4*(1/ν)^2 by positivity)
  have t3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1/ν)^6 by positivity)
  have p7 : 0 ≤ (1/ν)^7*rootShiftC ν ε := by positivity
  have p6 : 0 ≤ (1/ν)^6*rootShiftC ν ε := by positivity
  nlinarith [mul_nonneg p7 ht,mul_nonneg p6 ht]

end

end SlabHeat3D
