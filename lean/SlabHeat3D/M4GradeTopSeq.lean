import SlabHeat3D.M4GradeTop
import SlabHeat3D.M4GradeRestSeq
import SlabHeat3D.M4LocRdSeq
import SlabHeat3D.M4LastRdSeq
import SlabHeat3D.M4TopRiseSeq
import SlabHeat3D.M4ReadCont

/-!
# M4: the top grade of the read trial, its errors

Read-back item 3 on one slab (`top_rest_slab`): the errors of `grade_top` through the test coefficient
`j!|h|\le w_m\sqrt2N` (`test_coef_mul_le`). The diagonal error is `β_D` (`diag_seq`); the mass,
descent and return terms are all proportional to `W=‖w_mZ_m‖`, because at the top the descent bound is
the return segment itself, `‖b_0∫_0^T6(KU^*)Z_m‖\le|b_0|6jK_T‖Z_m‖` (`ret_seg_le`). Along the sequence
`∫_0^{B_*}W` is `e^{-k^8/2}`-small (`top_int_seq`), so these terms integrate to an exponentially small error.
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

set_option maxHeartbeats 8000000 in
/-- **The errors of the top grade, on one slab.** -/
theorem top_rest_slab (hn : 0<n) (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ)
    (hb0 : b0=n*ε^2) (rg : ℕ → ℝ) (hεr0 : 0 ≤ ε*rg (i+1)) (hεr : ε*rg (i+1) ≤ 1/2)
    (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ i+2 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (h : ∀ k,SlotArray J (2*k+2)) (hh : SlotSymmetric (h (i+1))) {N : ℝ}
    (hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) (h (i+1))).val‖ ≤ N)
    {βD KT0 T : ℝ}
    (hdiag : (n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i
            (-(star194 (U) 1 ε*(D)ᵀ)))).val) ≤ βD)
    (hT : 0 ≤ T) (hKT : (∫ t in (0)..T,‖kernel197 (U) t true‖) ≤ KT0)
    {B1 B2 BS : ℝ}
    (h1 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r)-
      cSum (j:=2*i+4) (Bloc (U) T) (zTTr hε hs b0 Hh sc a τ z χ C P i r))| ≤ B1)
    (h2 : |testF (Eg (i+1)) (h (i+1)) (grP (U) Hh a τ z (2*i+4)
      (recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r))| ≤ B2)
    (hS : |3*(n:ℝ)*ε*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) ⟨selectedDrift (U) (U)⁻¹
      (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val,
      fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).2 p t⟩).val t).re)| ≤ BS) :
    |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| ≤
      Real.sqrt 2*N*(facW i*(3/2*βD))+
      (|b0| *(Real.sqrt 2*N*(3/2*(((2*i+4:ℕ):ℝ)*(ε*staticCost203 1))))+
        Real.sqrt 2*N*(|b0| *(6*((2*i+4:ℕ):ℝ)*KT0))+|b0| *(ε*rg (i+1)*(6*((2*i+4:ℕ):ℝ)*KT0)*Real.sqrt 2*N))*
        ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖+
      |b0*((2*(i+1)+2).factorial:ℝ)| *(B1+B2)+BS := by
  set Zi := zTTr hε hs b0 Hh sc a τ z χ C P i r with hZid
  have hu : (U)ᵀ=U := energy_root_symm one_pos hε hs
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hb := abs_nonneg b0
  have hfw := (facW_pos i).le
  have hKT0 : 0 ≤ KT0 := le_trans (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _) hKT
  have hseg := ret_seg_le hn hu le_rfl hT hKT (j:=2*i+4) Zi
  have hdesc : ‖b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 (U) t) :
      Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)))) Zi‖ ≤ |b0| *(6*((2*i+4:ℕ):ℝ)*KT0*‖Zi‖) := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hseg hb
  have key := grade_top hε hs b0 Hh sc a τ z χ C hχ P r i hT hb0 rg hεr0 Og Eg Qg hD h hh
    (star194 (U) 1 ε) hdesc h1 h2 hS
  refine key.trans ?_
  have hc0 : ∀ v : ComplexSlots J (2*i+4),0 ≤ cLength v := fun v => Real.sqrt_nonneg _
  have hnr : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have t1 := test_coef_mul_le hε (hD (i+1) (by omega)) hεr hh hN
    (y:=(1+ε*rg (i+1))*((n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)))
    (mul_nonneg (by linarith) (mul_nonneg hnr (hc0 _)))
  rw [facW_eq_sqrt] at t1
  have t1' : (1+ε*rg (i+1))*((n:ℝ)*cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)) ≤
      3/2*βD := mul_le_mul (by linarith) hdiag (mul_nonneg hnr (hc0 _)) (by
        have := mul_nonneg hnr (hc0 ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val))
        linarith)
  have T1 := t1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1' hfw) (by positivity))
  have T2 := mass_term_le hε hs hb0 (hD (i+1) (by omega)) hεr0 hεr hh hN Zi
  have T4 := test_coef_mul_le hε (hD (i+1) (by omega)) hεr hh hN (y:=|b0| *(6*((2*i+4:ℕ):ℝ)*KT0*‖Zi‖)) (by positivity)
  rw [facW_eq_sqrt] at T4
  have T5 := ret_term_le hε hs (b0:=b0) (hD (i+1) (by omega)) hεr0 hεr hh hN Zi _ hseg
  have hW : facW i*(|b0| *(6*((2*i+4:ℕ):ℝ)*KT0*‖Zi‖))=|b0| *(6*((2*i+4:ℕ):ℝ)*KT0)*‖facW i • Zi‖ := by
    rw [norm_facW_smul]; ring
  rw [hW] at T4
  have e1 : ((2*(i+1)+2).factorial:ℝ)*((n:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*
      cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)))) =
      ((2*(i+1)+2).factorial:ℝ)*(Real.sqrt (∑ t,h (i+1) t^2)*((1+ε*rg (i+1))*((n:ℝ)*
      cLength ((Qg (i+1) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)))).val-
          harmonicAction (U) (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((3*ε:ℝ):ℂ) • selectedDrift (U) (U)⁻¹ (symC _ (sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))).val-
          ((ε^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym hε hs b0 Hh sc a τ z χ C hχ P r i (-(star194 (U) 1 ε*(D)ᵀ)))).val)))) := by ring
  rw [e1]
  nlinarith [T1,T2,T4,T5]

section seq
open Filter Topology Set
variable {nS : ℕ → ℕ}

/-- The coefficient of `∫‖w_mZ_m‖` in the top grade is `e^{O((1+k)^5)}`. -/
theorem polyExp_topG (εS : ℕ → ℝ) (hε0 : ∀ k,0 ≤ εS k) (hε1 : ∀ᶠ k in atTop,εS k ≤ 1)
    {c Cd A0 A1 : ℝ} (hc : 0 ≤ c) (hCd : 0 ≤ Cd) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) :
    PolyExp nS 5 (fun k => Real.exp (c*((mTest (nS k):ℝ)+2))*((2*(mTest (nS k):ℝ)+4)*
      (A0+A1*(εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4))))*(1+(cutDegree (nS k):ℝ))^2) := by
  have hk0 : ∀ n : ℕ,0 ≤ (cutDegree n:ℝ) := fun _ => Nat.cast_nonneg _
  have hm := mTest_lin
  have h5 := fun n => one_add_le_pow5 _ (hk0 n)
  have he2 : PolyExp nS 5 (fun k => Real.exp (c*((mTest (nS k):ℝ)+2))) :=
    polyExp_exp (C:=36*c) (by positivity) (Eventually.of_forall fun k => by
      have := mul_le_mul_of_nonneg_left (show (mTest (nS k):ℝ)+2 ≤ 36*(1+(cutDegree (nS k):ℝ)) by
        linarith [hm (nS k),hk0 (nS k)]) hc
      have := h5 (nS k); nlinarith)
  have hj : PolyExp nS 5 (fun k => 2*(mTest (nS k):ℝ)+4) :=
    polyExp_poly (C:=72) (by norm_num) (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity)]
      have := h5 (nS k); linarith [hm (nS k),hk0 (nS k)])
  have hm3 : ∀ k,((mTest (nS k)+3:ℕ):ℝ) ≤ 37*(1+(cutDegree (nS k):ℝ)) := fun k => by
    push_cast; linarith [hm (nS k),hk0 (nS k)]
  have hed : PolyExp nS 5 (fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) :=
    polyExp_exp (C:=Cd*37^4) (by positivity) (Eventually.of_forall fun k => by
      have h1 : ((mTest (nS k)+3:ℕ):ℝ)^4 ≤ (37*(1+(cutDegree (nS k):ℝ)))^4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hm3 k) 4
      have h2 : (1+(cutDegree (nS k):ℝ))^4 ≤ (1+(cutDegree (nS k):ℝ))^5 :=
        pow_le_pow_right₀ (by linarith [hk0 (nS k)]) (by norm_num)
      have : ((mTest (nS k)+3:ℕ):ℝ)^4 ≤ 37^4*(1+(cutDegree (nS k):ℝ))^5 := by nlinarith
      calc Cd*((mTest (nS k)+3:ℕ):ℝ)^4 ≤ Cd*(37^4*(1+(cutDegree (nS k):ℝ))^5) :=
            mul_le_mul_of_nonneg_left this hCd
        _ = _ := by ring)
  have hρ : PolyExp nS 5 (fun k => εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) :=
    hed.mono (by
      filter_upwards [hε1] with k hk
      rw [abs_mul,abs_of_nonneg (hε0 k)]
      exact mul_le_of_le_one_left (abs_nonneg _) hk)
  have hk2 : PolyExp nS 5 (fun k => (1+(cutDegree (nS k):ℝ))^2) :=
    polyExp_poly (C:=1) zero_le_one (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith [hk0 (nS k)]) (by norm_num))
  exact (he2.mul (hj.mul ((PolyExp.const 5 A0).add ((PolyExp.const 5 A1).mul hρ)))).mul hk2

set_option maxHeartbeats 16000000 in
/-- **The top grade along the sequence**, with the selected drift kept as `σ`. -/
theorem grade_top_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (hh : ∀ j,SlotSymmetric (h j))
        (exc : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))) {σ : ℝ},
      (∀ r ∈ Icc 0 (testB (nS k)),|3*(nS k:ℝ)*εS k*(((2*(mTest (nS k)+1)+2).factorial:ℝ)*∑ t,h (mTest (nS k)+1) t*
        ((Eg (mTest (nS k)+1) ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
            (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) (mTest (nS k)) r))).val,
          fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
            (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k))
            (mTest (nS k)) r))).2 p t⟩).val t).re)| ≤ σ) →
      ∫ r in (0)..testB (nS k),|lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h (mTest (nS k))+
        lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
          (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (mTest (nS k))| ≤
        e k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖)+
        testB (nS k)*σ := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  obtain ⟨βD,hβN,hβ0,hβev⟩ := diag_seq nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat hCd
  obtain ⟨e1,he1,hlev⟩ := loc_rd_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hc
  obtain ⟨e2,he2,hlast⟩ := last_rd_seq nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat hc
  obtain ⟨Dt,hD0,htop⟩ := top_int_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  obtain ⟨Ek,Ck,hEk,-,hCk0,hker⟩ := kernel_tail (A:=1/aM) one_pos (by positivity)
  set mk : ℕ → ℝ := fun k => (mTest (nS k):ℝ) with hmkd
  set eN2 : ℕ → ℝ := fun k => Real.exp (c*(mk k+2)) with heNd
  set ρm : ℕ → ℝ := fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) with hρmd
  set c3 : ℝ := staticCost203 1 with hc3d
  have hc30 : 0 ≤ c3 := static_pos203 1
  set A0 : ℝ := 3/2*c3+6*Ck with hA0d
  set A1 : ℝ := 6*Ck with hA1d
  set g : ℕ → ℝ := fun k => eN2 k*((2*mk k+4)*(A0+A1*(εS k*ρm k)))*(1+(cutDegree (nS k):ℝ))^2 with hgd
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  have hfw : Coarse nS (fun k => facW (mTest (nS k))) :=
    coarse_facW hn _ (Eventually.of_forall fun k => by have := mTest_le (nS k); omega)
  have heN : Coarse nS eN2 := (coarse_exp_mTest hn (show 0 ≤ 2*c by positivity)).mono
    (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by simp only [mk]; nlinarith [(Nat.cast_nonneg (α:=ℝ) (mTest (nS k)))]))
  have cρ : Coarse nS ρm := (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  have e5 : ∀ᶠ k in atTop,εS k ≤ 1 := hε.eventually (Iic_mem_nhds one_pos)
  have hG : PolyExp nS 5 g := polyExp_topG εS hε0 e5 hc hCd (by positivity) (by positivity)
  set f0 : ℕ → ℝ := fun k => Real.sqrt 2*eN2 k*(facW (mTest (nS k))*(3/2*βD k)) with hf0d
  have hf0 : Negl nS f0 := (hβN.mul_coarse hn (((Coarse.const hn (Real.sqrt 2)).mul hn heN).mul hn
      (hfw.mul hn (Coarse.const hn (3/2))))).mono (Eventually.of_forall fun k => le_of_eq (congrArg _ (by
        simp only [hf0d]; ring)))
  refine ⟨fun k => ((cutDegree (nS k):ℝ)+1)*(f0 k+|e1 k|+|e2 k|)+
      Real.sqrt 2*ℓ1*Dt*(g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2))),?_,?_⟩
  · have hA : ExpSmall nS (fun k => f0 k+|e1 k|+|e2 k|) :=
      (((hf0.expSmall hn).add hn (he1.mono (Eventually.of_forall fun k => (abs_abs _).le))).add hn
        (he2.mono (Eventually.of_forall fun k => (abs_abs _).le)))
    exact ((hA.mul_lin hn (C:=1) zero_le_one (Eventually.of_forall fun k => by
        rw [abs_of_nonneg (by positivity)]; linarith))).add hn
      ((expSmall_polyExp_k8 hn (a:=5) (by norm_num) hG).const_mul hn (Real.sqrt 2*ℓ1*Dt))
  -- the eventual facts
  have e1' : ∀ᶠ k in atTop,(1:ℝ) ≤ nS k := npos_eventually hn
  have e2' : ∀ᶠ k in atTop,εS k ≤ Ek := hε.eventually (Iic_mem_nhds hEk)
  have e3 : ∀ᶠ k in atTop,εS k*ρm k ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  have e4 : ∀ᶠ k in atTop,Tst (nS k) ≤ Ustar (nS k) := by
    filter_upwards [coarse_Tst_rpow hn (C0:=1) zero_le_one (1/10000) (by norm_num)] with k hk
    rw [Real.rpow_one,abs_of_nonneg (by unfold Tst; positivity)] at hk; exact hk
  filter_upwards [hβev,hlev,hlast,htop,e1',e2',e3,e4,e5] with k hβk hlk hlak htk hn1 hεE hερ hTU hε1
  intro C hχ hCs hC1 rg Og Eg Qg hD hrg0 hrgle x h hh exc σ hσ
  have hmS : mTest (nS k)+1+1 < mStar (nS k)+2 := by have := mTest_le (nS k); omega
  set L := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLd
  set LP := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖
    with hLPd
  have hL0 : 0 ≤ L := norm_nonneg _
  have hLP0 : 0 ≤ LP := norm_nonneg _
  have hN : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(mTest (nS k)+1))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (mTest (nS k)+1))).val‖ ≤
      eN2 k*L := by
    have := grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨mTest (nS k)+1+1,hmS⟩ x
    have e : ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(mTest (nS k)+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (mTest (nS k)+1))).val‖=
        ‖(grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨mTest (nS k)+1+1,hmS⟩ x :
          gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one (hε0 k) (d:=2*(mTest (nS k)+1))
        (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (mTest (nS k)+1))).val=_ from
          exc (mTest (nS k)+1) (by have := mTest_le (nS k); omega)]; rfl
    rw [e]; refine this.trans (le_of_eq ?_)
    simp only [eN2,mk]; congr 2; push_cast; ring
  have hT0 : 0 ≤ Tst (nS k) := by unfold Tst; positivity
  have hUn : Ustar (nS k) ≤ nS k := Ustar_le_self hn1
  have hnA : (nS k:ℝ) ≤ 1/aM*MS k := by
    rw [one_div_mul_eq_div,le_div_iff₀ haM]; linarith [hM k]
  have hKT := hker (nS k) (MS k) hnA (εS k) (hε0 k) hεE (hs k) le_rfl hT0 (hTU.trans hUn)
  rw [add_zero,Real.one_rpow,mul_one] at hKT
  have hρ1 : rg (mTest (nS k)+1) ≤ ρm k := hrgle _
  have hεr0 : 0 ≤ εS k*rg (mTest (nS k)+1) := mul_nonneg (hε0 k) (hrg0 _)
  have hεr : εS k*rg (mTest (nS k)+1) ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left hρ1 (hε0 k)) hερ
  have hb0 : |(nS k:ℝ)*εS k^2| ≤ ℓ1 := by rw [abs_of_nonneg (by have := hε0 k; positivity)]; exact hnε1 k
  have hj : ((2*mTest (nS k)+4:ℕ):ℝ)=2*mk k+4 := by simp only [mk]; push_cast; ring
  have hN0 : 0 ≤ eN2 k*L := by positivity
  set Γ : ℝ := Real.sqrt 2*(eN2 k*L)*ℓ1*((2*mk k+4)*(A0+A1*(εS k*ρm k))) with hΓd
  have hΓ0 : 0 ≤ Γ := by have := hε0 k; positivity
  set Apt : ℝ := Real.sqrt 2*(eN2 k*L)*(facW (mTest (nS k))*(3/2*βD k))+|e1 k| *(L+LP)+|e2 k| *L with hAptd
  have hpt : ∀ r ∈ Icc 0 (testB (nS k)),|lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h (mTest (nS k))+
      lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
        (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (mTest (nS k))| ≤
      (Apt+σ)+Γ*‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k))
        (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖ := by
    intro r hr
    have key := top_rest_slab (hε0 k) (hs k) (by exact_mod_cast hn1) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
      (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r (mTest (nS k)) rfl rg
      hεr0 hεr Og Eg Qg (fun j hj => hD j (by omega)) h (hh _) hN
      (hβk C hχ hCs hC1 (mTest (nS k)) le_rfl r hr (rg _) (Og _) (Eg _) (Qg _) (hD _ (by omega)) (hrg0 _) (hrgle _))
      hT0 hKT le_rfl le_rfl (hσ r hr)
    have l1 := hlk C hCs hC1 (mTest (nS k)) le_rfl r hr (hD (mTest (nS k)+1) (by omega)) hεr0 hεr x h hh exc
    have l2 := hlak C hCs hC1 (mTest (nS k)) le_rfl r hr (hD (mTest (nS k)+1) (by omega)) hεr0 hεr x h hh exc
    set W := ‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k))
        (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖ with hWd
    have hW0 : 0 ≤ W := norm_nonneg _
    have hfw0 := (facW_pos (mTest (nS k))).le
    have hβ := hβ0 k
    have hε' := hε0 k
    have hrg := hrg0 (mTest (nS k)+1)
    have hGam : (|(nS k:ℝ)*εS k^2| *(Real.sqrt 2*(eN2 k*L)*(3/2*(((2*mTest (nS k)+4:ℕ):ℝ)*(εS k*staticCost203 1))))+
        Real.sqrt 2*(eN2 k*L)*(|(nS k:ℝ)*εS k^2| *(6*((2*mTest (nS k)+4:ℕ):ℝ)*Ck))+
        |(nS k:ℝ)*εS k^2| *(εS k*rg (mTest (nS k)+1)*(6*((2*mTest (nS k)+4:ℕ):ℝ)*Ck)*Real.sqrt 2*(eN2 k*L))) ≤ Γ := by
      rw [hj]
      have e : |(nS k:ℝ)*εS k^2| *(Real.sqrt 2*(eN2 k*L)*(3/2*((2*mk k+4)*(εS k*staticCost203 1))))+
          Real.sqrt 2*(eN2 k*L)*(|(nS k:ℝ)*εS k^2| *(6*(2*mk k+4)*Ck))+
          |(nS k:ℝ)*εS k^2| *(εS k*rg (mTest (nS k)+1)*(6*(2*mk k+4)*Ck)*Real.sqrt 2*(eN2 k*L)) =
          Real.sqrt 2*(eN2 k*L)*|(nS k:ℝ)*εS k^2| *((2*mk k+4)*(3/2*c3*εS k+6*Ck+6*Ck*(εS k*rg (mTest (nS k)+1)))) := by
        simp only [c3]; ring
      rw [e]
      have hm0 : 0 ≤ 2*mk k+4 := by simp only [mk]; positivity
      have i1 : 3/2*c3*εS k+6*Ck+6*Ck*(εS k*rg (mTest (nS k)+1)) ≤ A0+A1*(εS k*ρm k) := by
        simp only [A0,A1]
        have := mul_le_mul_of_nonneg_left hε1 (show 0 ≤ 3/2*c3 by positivity)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ1 hε') (show 0 ≤ 6*Ck by positivity)
        nlinarith
      simp only [Γ]
      have : 0 ≤ 3/2*c3*εS k+6*Ck+6*Ck*(εS k*rg (mTest (nS k)+1)) := by positivity
      calc Real.sqrt 2*(eN2 k*L)*|(nS k:ℝ)*εS k^2| *((2*mk k+4)*(3/2*c3*εS k+6*Ck+6*Ck*(εS k*rg (mTest (nS k)+1))))
          ≤ Real.sqrt 2*(eN2 k*L)*ℓ1*((2*mk k+4)*(A0+A1*(εS k*ρm k))) := by gcongr
        _ = _ := rfl
    have hB := mul_le_mul_of_nonneg_right hGam hW0
    have hB12 : |(nS k:ℝ)*εS k^2*((2*(mTest (nS k)+1)+2).factorial:ℝ)| *
        (|testF (Eg (mTest (nS k)+1)) (h (mTest (nS k)+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (Tst (nS k)^C0) (a k) (τ k) (z k) (2*mTest (nS k)+4)
            (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
              (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r)-
          cSum (j:=2*mTest (nS k)+4) (Bloc (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k)))
            (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
              (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r))|+
        |testF (Eg (mTest (nS k)+1)) (h (mTest (nS k)+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (Tst (nS k)^C0) (a k) (τ k) (z k) (2*mTest (nS k)+4)
            (recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
              (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
              (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
              (src0Tr (hε0 k) (hs k) C) (mTest (nS k)) (Pstar (nS k)) r))|) ≤ |e1 k| *(L+LP)+|e2 k| *L := by
      rw [mul_add]
      exact add_le_add (l1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (l2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0))
    refine key.trans ?_
    simp only [Apt]
    linarith
  have hcL : Continuous fun r => |lvA (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg Qg h (mTest (nS k))+
      lvG (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
        (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h (mTest (nS k))| :=
    ((lvA_cont (hε0 k) (hs k) _ _ _ _ _ _ _ C hχ _ Eg Qg h _).add (lvG_cont (hε0 k) (hs k) _ _ _ _ _ _ _ C hχ _ Eg h _)).abs
  have hcW : Continuous fun r => ‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
      (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖ :=
    ((zTTr_cont (hε0 k) (hs k) _ _ _ _ _ _ hχ C _ _).const_smul _).norm
  have hB0 : 0 ≤ testB (nS k) := zero_le_one.trans (one_le_testB _)
  have hiW : IntervalIntegrable (fun r => Γ*‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
      (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖) MeasureTheory.volume 0 (testB (nS k)) :=
    (continuous_const.mul hcW).intervalIntegrable _ _
  have hint := htk (WithLp.toLp 2 (matSlot C)) hCs hC1
  have hIW : (∫ r in (0)..testB (nS k),‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
      (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖) ≤
      Dt*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := hint
  calc _ ≤ ∫ r in (0)..testB (nS k),((Apt+σ)+Γ*‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
        (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖) :=
        intervalIntegral.integral_mono_on hB0 (hcL.intervalIntegrable _ _)
          ((continuous_const.add (continuous_const.mul hcW)).intervalIntegrable _ _) hpt
    _ = testB (nS k)*(Apt+σ)+Γ*∫ r in (0)..testB (nS k),‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
        (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) r‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hiW,
          intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
    _ ≤ testB (nS k)*(Apt+σ)+Γ*(Dt*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2))) := by
        gcongr
    _ ≤ _ := by
        have hX0 : 0 ≤ f0 k+|e1 k|+|e2 k| := by
          have := hβ0 k; have := (facW_pos (mTest (nS k))).le; simp only [f0]; positivity
        have hf00 : 0 ≤ f0 k := by have := hβ0 k; have := (facW_pos (mTest (nS k))).le; simp only [f0]; positivity
        have hBk : testB (nS k) ≤ (cutDegree (nS k):ℝ)+1 := testB_le _
        have hg0 : 0 ≤ g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := by
          have := hε0 k; simp only [g,mk]; positivity
        have eq1 : testB (nS k)*(Apt+σ)+Γ*(Dt*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2))) =
            testB (nS k)*(f0 k*L+|e1 k| *(L+LP)+|e2 k| *L)+
              Real.sqrt 2*ℓ1*Dt*(g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2)))*L+testB (nS k)*σ := by
          simp only [Apt,Γ,f0,g]; ring
        rw [eq1]
        have s1 : f0 k*L+|e1 k| *(L+LP)+|e2 k| *L ≤ (f0 k+|e1 k|+|e2 k|)*(L+LP) := by
          nlinarith [abs_nonneg (e1 k),abs_nonneg (e2 k)]
        have s2 := mul_le_mul hBk s1 (by positivity) (by positivity)
        have s3 : Real.sqrt 2*ℓ1*Dt*(g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2)))*L ≤
            Real.sqrt 2*ℓ1*Dt*(g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2)))*(L+LP) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        show _ ≤ (((cutDegree (nS k):ℝ)+1)*(f0 k+|e1 k|+|e2 k|)+
          Real.sqrt 2*ℓ1*Dt*(g k*Real.exp (-((cutDegree (nS k):ℝ)^8/2))))*(L+LP)+testB (nS k)*σ
        nlinarith

end seq

end
end SlabHeat3D
