import SlabHeat3D.M4GradeTrial
import SlabHeat3D.M4ReadGrade
import SlabHeat3D.M4DirWtCmp
import SlabHeat3D.M4GrLocK
import SlabHeat3D.M4RiseSharp
import SlabHeat3D.Local203Static
import SlabHeat3D.SlotEstimates

/-!
# M4: the `O(ε)` errors of a middle grade

Read-back item 2, the errors of `grade_full` that carry an extra `ε`. The test coefficient is read
by its observable (`test_coef_le`: `\sqrt{j!}|h|\le\sqrt2N` when `‖O_jh‖\le N`, `εr\le1/2`), so
`j!|h|\,|Y|\le\sqrt2N\,\sqrt{j!}|Y|` and the remaining `\sqrt{j!}` goes into the energy
`‖\sqrt{j!}Z_i‖`. `mass_term_le`: with `D_{mm}=` `star194` the mass-shift term is
`|b_0|j!|h|(1+εr)‖(-D_{mm}C^T-6K_q)_{[j]}Z‖\le|b_0|\sqrt2N\frac32\,jε\,c_{203}‖\sqrt{j!}Z‖`
(`static_matrix203`, growing.tex le:gr-identities line 4, the static part `-D_{\rm stat}C^T=6K_q+O(ε)`).
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

/-- `\sqrt{j!}|h|\le\sqrt2N`. -/
theorem test_coef_le {i : ℕ} {ε r : ℝ} (hε : 0 ≤ ε) {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U 1 1 ε r O E Q) (hεr : ε*r ≤ 1/2)
    {h : SlotArray J (2*i+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*i) U h).val‖ ≤ N) :
    Real.sqrt ((2*i+2).factorial:ℝ)*Real.sqrt (∑ t,h t^2) ≤ Real.sqrt 2*N := by
  set jf : ℝ := ((2*i+2).factorial:ℝ) with hjf
  have hjf0 : 0 < jf := by rw [hjf]; exact_mod_cast Nat.factorial_pos _
  have hlow := slotObs_norm_sq_ge one_pos zero_le_one hε hD hh
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hh2 : jf*∑ t,h t^2 ≤ 2*N^2 := by
    have h1 : jf*(1/2)*∑ t,h t^2 ≤ jf*(1-ε*r)*∑ t,h t^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hjf0.le) (sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : ‖(slotObservable one_pos zero_le_one hε (d:=2*i) U h).val‖^2 ≤ N^2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    linarith
  rw [← Real.sqrt_mul hjf0.le,← Real.sqrt_sq hN0,← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hh2

/-- `j!|h|\,y\le\sqrt2N\sqrt{j!}y`. -/
theorem test_coef_mul_le {i : ℕ} {ε r : ℝ} (hε : 0 ≤ ε) {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U 1 1 ε r O E Q) (hεr : ε*r ≤ 1/2)
    {h : SlotArray J (2*i+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*i) U h).val‖ ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ((2*i+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*y) ≤ Real.sqrt 2*N*(Real.sqrt ((2*i+2).factorial:ℝ)*y) := by
  have := test_coef_le hε hD hεr hh hN
  have hj : ((2*i+2).factorial:ℝ)=Real.sqrt ((2*i+2).factorial:ℝ)*Real.sqrt ((2*i+2).factorial:ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  calc ((2*i+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*y)
      = (Real.sqrt ((2*i+2).factorial:ℝ)*Real.sqrt (∑ t,h t^2))*(Real.sqrt ((2*i+2).factorial:ℝ)*y) := by
        nth_rewrite 1 [hj]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

theorem cSum_le_mat {j : ℕ} (X : Matrix J J ℝ) (Z : Ten J j) : ‖cSum X Z‖ ≤ j*‖X‖*‖Z‖ := by
  refine (cSum_leg_le X Z).trans ?_
  calc ∑ a : Fin j,‖legOp X a Z‖ ≤ ∑ _a : Fin j,‖X‖*‖Z‖ := sum_le_sum fun a _ => legOp_norm_mat X a Z
    _ = _ := by simp; ring

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

/-- **The mass-shift error of a grade.** -/
theorem mass_term_le {i : ℕ} {r b0 : ℝ} (hb0 : b0=n*ε^2) {O : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate (U) 1 1 ε r O E Q) (hεr0 : 0 ≤ ε*r) (hεr : ε*r ≤ 1/2)
    {h : SlotArray J (2*(i+1)+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖ ≤ N) (Z : Ten J (2*i+4)) :
    |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(1+ε*r)*
        ‖cSum (j:=2*i+4) (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z‖) ≤
      |b0| *(Real.sqrt 2*N*(3/2*(((2*i+4:ℕ):ℝ)*(ε*staticCost203 1))*‖facW i • Z‖)) := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  rcases hε.lt_or_eq with hp | h0
  · have hX := (static_matrix203 (n:=n) (M:=M) one_pos hε hs hp).2
    have hc := cSum_le_mat (j:=2*i+4) (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z
    have hy : ‖cSum (j:=2*i+4) (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z‖ ≤
        ((2*i+4:ℕ):ℝ)*(ε*staticCost203 1)*‖Z‖ :=
      hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) (norm_nonneg _))
    have hcm := test_coef_mul_le hε hD hεr hh hN (y:=(1+ε*r)*‖cSum (j:=2*i+4)
      (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z‖) (by positivity)
    have hfw : ‖facW i • Z‖=Real.sqrt ((2*(i+1)+2).factorial:ℝ)*‖Z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos i),facW]
      congr 3
    have hsc : 0 ≤ staticCost203 1 := static_pos203 1
    rw [mul_assoc (|b0|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(1+ε*r)*‖cSum (j:=2*i+4)
          (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z‖)
        = ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*((1+ε*r)*‖cSum (j:=2*i+4)
          (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) Z‖)) := by ring
      _ ≤ _ := hcm
      _ ≤ Real.sqrt 2*N*(Real.sqrt ((2*(i+1)+2).factorial:ℝ)*(3/2*(((2*i+4:ℕ):ℝ)*(ε*staticCost203 1)*‖Z‖))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (by positivity)
          exact mul_le_mul (by linarith) hy (norm_nonneg _) (by norm_num)
      _ = _ := by rw [hfw]; ring
  · subst h0
    have : b0=0 := by rw [hb0]; ring
    rw [this]; simp

/-- `\sqrt{(d+3)!}|𝖱a|\le c_𝖱\sqrt{(d+1)!}|a|` (`physical_raise_size`). -/
theorem raise_sqrt_le {d : ℕ} (a : SlotArray J (d+1)) :
    Real.sqrt ((d+3).factorial:ℝ)*Real.sqrt (∑ t,slotRaise (U)⁻¹ a t^2) ≤
      raiseCost 1 d*(Real.sqrt ((d+1).factorial:ℝ)*Real.sqrt (∑ t,a t^2)) := by
  have h := physical_raise_size one_pos zero_le_one hε hs a
  have hV := slab_volume_pos (n:=n) (M:=M)
  unfold slotSize at h
  rw [slot_metric_self,slot_metric_self] at h
  unfold slotSq at h
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)] at h
  have hsV := Real.sqrt_pos.2 hV
  rw [div_le_iff₀ hsV,mul_assoc,div_mul_cancel₀ _ hsV.ne'] at h
  exact h

/-- **The `ε^2r'` error of a grade.** -/
theorem eps2_term_le {i : ℕ} {r r' : ℝ} {O : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate (U) 1 1 ε r O E Q) (hεr : ε*r ≤ 1/2) (hr' : 0 ≤ r')
    {h : SlotArray J (2*(i+1)+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖ ≤ N) (Z : Ten J (2*(i+1)+4))
    (hZ : SlotSymmetric Z.ofLp) :
    |(n:ℝ)*ε| *(((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2)*
        (ε^2*r'*cLength (symC _ hZ).val))) ≤
      |(n:ℝ)*ε| *(ε^2*r'*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N)*‖facW (i+1) • Z‖)) := by
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hR := raise_sqrt_le hε hs (d:=2*(i+1)+1) h
  have hc := test_coef_le hε hD hεr hh hN
  have hL : cLength (symC _ hZ).val=‖Z‖ := by
    rw [symC,cLength_cSlots_sq,EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs,sq_abs]
  have hfw : ‖facW (i+1) • Z‖=Real.sqrt ((2*(i+2)+2).factorial:ℝ)*‖Z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos _),facW]
    congr 1
  have hj : ((2*(i+2)+2).factorial:ℝ)=Real.sqrt ((2*(i+2)+2).factorial:ℝ)*Real.sqrt ((2*(i+2)+2).factorial:ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hrc : 0 ≤ raiseCost 1 (2*(i+1)+1) := Real.sqrt_nonneg _
  have hR' : Real.sqrt ((2*(i+2)+2).factorial:ℝ)*Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2) ≤
      raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N) := by
    have e1 : ((2*(i+1)+1+3).factorial:ℝ)=((2*(i+2)+2).factorial:ℝ) := by
      rw [show 2*(i+1)+1+3=2*(i+2)+2 by ring]
    have e2 : ((2*(i+1)+1+1).factorial:ℝ)=((2*(i+1)+2).factorial:ℝ) := by
      rw [show 2*(i+1)+1+1=2*(i+1)+2 by ring]
    rw [e1,e2] at hR
    exact hR.trans (mul_le_mul_of_nonneg_left hc hrc)
  rw [hL,hfw]
  calc ((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2)*(ε^2*r'*‖Z‖))
      = (ε^2*r')*((Real.sqrt ((2*(i+2)+2).factorial:ℝ)*Real.sqrt (∑ t,slotRaise (U)⁻¹ h t^2))*
          (Real.sqrt ((2*(i+2)+2).factorial:ℝ)*‖Z‖)) := by nth_rewrite 1 [hj]; ring
    _ ≤ (ε^2*r')*((raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N))*(Real.sqrt ((2*(i+2)+2).factorial:ℝ)*‖Z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR' (by positivity)) (by positivity)
    _ = _ := by ring

/-- **The `εr` return error of a grade**, for any bound `‖T_rZ‖\le K_T‖Z‖`. -/
theorem ret_term_le {i : ℕ} {r b0 : ℝ} {O : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate (U) 1 1 ε r O E Q) (hεr0 : 0 ≤ ε*r) (hεr : ε*r ≤ 1/2)
    {h : SlotArray J (2*(i+1)+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖ ≤ N) (Z TZ : Ten J (2*i+4)) {KT : ℝ}
    (hT : ‖TZ‖ ≤ KT*‖Z‖) :
    |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(ε*r*‖TZ‖)) ≤
      |b0| *(ε*r*KT*(Real.sqrt 2*N*‖facW i • Z‖)) := by
  have hKT : 0 ≤ KT*‖Z‖ := (norm_nonneg _).trans hT
  have hcm := test_coef_mul_le hε hD hεr hh hN (y:=ε*r*(KT*‖Z‖)) (by positivity)
  have hfw : ‖facW i • Z‖=Real.sqrt ((2*(i+1)+2).factorial:ℝ)*‖Z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos i),facW]
    congr 3
  rw [mul_assoc (|b0|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(ε*r*‖TZ‖))
      ≤ ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(ε*r*(KT*‖Z‖))) := by gcongr
    _ ≤ _ := hcm
    _ = _ := by rw [hfw]; ring

end
end SlabHeat3D
