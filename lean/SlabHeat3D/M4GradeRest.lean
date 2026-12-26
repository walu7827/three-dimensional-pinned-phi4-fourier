import SlabHeat3D.M4GradeSmall
import SlabHeat3D.M4DescCut
import SlabHeat3D.M4GramSeq

/-!
# M4: the remaining errors of a middle grade, on one slab

Read-back item 2: `grade_trial` bounds the grade `A_i+G_i+L_{i+1}` by the errors of `grade_full` plus the
four inputs `B_1,B_2,B_S,B_G`. `grade_rest_slab` bounds the errors of `grade_full`, each through the test
coefficient `j!|h|\le w_i\sqrt2N` (`test_coef_mul_le`) and the energy size `‖w_iZ_i‖\le E`:
* the diagonal second-order error, by its `n`-scaled length `β_D` (`diag_seq`);
* the `D_{mm}` and static terms (`mass_term_le`), the `ε^2ρ` term of the next level (`eps2_term_le`);
* the descent `e_D`: the descent against the returns up to `T_d` (`desc_seq`, `T_d=U_*`), moved to the
  cut `T` of the localisation (`desc_cut_change`, the kernel tail `K_t`);
* the return term `b_0ερ‖∫_0^T6(KU^*)Z‖\le b_0ερ\,6jK_T‖Z‖` (`ret_seg_le`, `ret_term_le`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

theorem facW_eq_sqrt (i : ℕ) : Real.sqrt ((2*(i+1)+2).factorial:ℝ)=facW i := by
  unfold facW; rw [show 2*(i+1)+2=2*i+4 by ring]

theorem norm_facW_smul {j : ℕ} (i : ℕ) (Z : Ten J j) : ‖facW i • Z‖=facW i*‖Z‖ := by
  rw [norm_smul,Real.norm_of_nonneg (facW_pos i).le]

set_option maxHeartbeats 8000000 in
/-- **The remaining errors of a middle grade, on one slab.** -/
theorem grade_rest_slab (hn : 0<n) (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ)
    (hb0 : b0=n*ε^2) (rg : ℕ → ℝ) (hεr0 : 0 ≤ ε*rg (i+1)) (hεr : ε*rg (i+1) ≤ 1/2) (hr2 : 0 ≤ rg (i+2))
    (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ i+2 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (h : ∀ k,SlotArray J (2*k+2)) (hh : SlotSymmetric (h (i+1))) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) (h (i+1))).val‖ ≤ N)
    {E βD eS Kt KT0 T Td : ℝ}
    (hE0 : ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖ ≤ E)
    (hE1 : ‖facW (i+1) • zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r‖ ≤ E)
    (hdiag : (n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i
            (-(star194 (U) 1 ε*(D)ᵀ)))).val) ≤ βD)
    (hdesc0 : ‖((n:ℝ)*ε) • descL (U)⁻¹ (2*(i+1)+1) (zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r)+
      b0 • (∫ t in (0)..Td,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
        (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤ eS)
    (hT : 0 ≤ T) (hTd : T ≤ Td) (hKt : (∫ t in T..Td,‖kernel197 (U) t true‖) ≤ Kt)
    (hKT : (∫ t in (0)..T,‖kernel197 (U) t true‖) ≤ KT0) :
    ∃ eD : ℝ,
      ‖((n:ℝ)*ε) • descL (U)⁻¹ (2*(i+1)+1) (zTTr hε hs b0 Hh sc a τ z χ C P (i+1) r)+
        b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
          (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤ eD ∧
      (((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*
          cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val))))+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(1+ε*rg (i+1))*
          ‖cSum (j:=2*i+4) (-(star194 (U) 1 ε*(D)ᵀ)-(6:ℝ) • kernel197 (U) 0 false) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖))+
      (|(n:ℝ)*ε| *(((2*(i+2)+2).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise (U)⁻¹ (h (i+1)) t^2)*
          (ε^2*rg (i+2)*cLength (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r))).val)))+
        ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*eD)+
        |b0| *((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*(ε*rg (i+1)*
          ‖(∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))))
            (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖)))
      ≤ Real.sqrt 2*N*(facW i*(3/2*βD))+|b0| *(Real.sqrt 2*N*(3/2*(((2*i+4:ℕ):ℝ)*(ε*staticCost203 1))*E))+
        (|(n:ℝ)*ε| *(ε^2*rg (i+2)*(raiseCost 1 (2*(i+1)+1)*(Real.sqrt 2*N)*E))+
          Real.sqrt 2*N*(facW i*eS+|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*E))+
          |b0| *(ε*rg (i+1)*(6*((2*i+4:ℕ):ℝ)*KT0)*(Real.sqrt 2*N*E))) := by
  set Zi := zTTr hε hs b0 Hh sc a τ z χ C P i r with hZid
  have hu : (U)ᵀ=U := energy_root_symm one_pos hε hs
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hb := abs_nonneg b0
  have hfw := (facW_pos i).le
  have hfZ : facW i*‖Zi‖ ≤ E := by rw [← norm_facW_smul]; exact hE0
  refine ⟨eS+|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*‖Zi‖),desc_cut_change hn hu hT hTd hKt _ _ b0 hdesc0,?_⟩
  -- the diagonal error
  have hc0 : ∀ v : ComplexSlots J (2*i+4),0 ≤ cLength v := fun v => Real.sqrt_nonneg _
  have hnr : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have t1 := test_coef_mul_le hε (hD (i+1) (by omega)) hεr hh hN
    (y:=(1+ε*rg (i+1))*((n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)))
    (mul_nonneg (by linarith) (mul_nonneg hnr (hc0 _)))
  rw [facW_eq_sqrt] at t1
  have hβ0 : 0 ≤ βD := le_trans (mul_nonneg hnr (hc0 _)) hdiag
  have t1' : (1+ε*rg (i+1))*((n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)) ≤
      3/2*βD := mul_le_mul (by linarith) hdiag (mul_nonneg hnr (hc0 _)) (by norm_num)
  have T1 := t1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1' hfw) (by positivity))
  -- the mass term
  have T2 := (mass_term_le hε hs hb0 (hD (i+1) (by omega)) hεr0 hεr hh hN Zi).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE0 (by
      have := static_pos203 1; have := hε; positivity)) (by positivity)) hb)
  -- the `ε^2ρ` term
  have hZ1 := sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r)
  have T3 := (eps2_term_le hε hs (hD (i+1) (by omega)) hεr hr2 hh hN _ hZ1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 (by
      have := Real.sqrt_nonneg (∑ t,(slotRaise (U)⁻¹ (h (i+1)) t)^2)
      exact mul_nonneg (Real.sqrt_nonneg _) (by positivity))) (by positivity)) (abs_nonneg _))
  -- the descent
  have hKt0 : 0 ≤ Kt := le_trans (intervalIntegral.integral_nonneg hTd fun _ _ => norm_nonneg _) hKt
  have hKT0 : 0 ≤ KT0 := le_trans (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _) hKT
  have heS : 0 ≤ eS := (norm_nonneg _).trans hdesc0
  have T4 := test_coef_mul_le hε (hD (i+1) (by omega)) hεr hh hN (y:=eS+|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*‖Zi‖))
    (by positivity)
  rw [facW_eq_sqrt] at T4
  have T4' : facW i*(eS+|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*‖Zi‖)) ≤ facW i*eS+|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*E) := by
    have : facW i*(|b0| *(6*((2*i+4:ℕ):ℝ)*Kt*‖Zi‖))=|b0| *(6*((2*i+4:ℕ):ℝ)*Kt)*(facW i*‖Zi‖) := by ring
    rw [mul_add,this]
    have h6 : 0 ≤ |b0| *(6*((2*i+4:ℕ):ℝ)*Kt) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfZ h6]
  replace T4 := T4.trans (mul_le_mul_of_nonneg_left T4' (by positivity))
  -- the return term
  have hseg := ret_seg_le hn hu le_rfl hT hKT (j:=2*i+4) Zi
  have T5 := (ret_term_le hε hs (hD (i+1) (by omega)) hεr0 hεr hh hN Zi _ hseg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE0 (by positivity))
      (mul_nonneg hεr0 (by positivity))) hb)
  refine add_le_add (add_le_add (le_of_eq_of_le ?_ T1) T2) (add_le_add (add_le_add T3 T4) T5)
  ring

end
end SlabHeat3D
