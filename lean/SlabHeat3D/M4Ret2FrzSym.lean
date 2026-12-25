import SlabHeat3D.M4Ret2FrzS
import SlabHeat3D.M4DirSymNorm
import SlabHeat3D.M4Ret2Schur

/-!
# M4, le:dir-return: the frozen form of the symmetrized weight

The energy carries the symmetrized weight `S_s=\frac12(S_w+S_w^T)`. With the parities of the face
profiles (`f_E` even, `f_O` odd), the realized blocks of `symA` are symmetric, and only the `1/n`
correction `hcorr` is not: `‖symA-symA^T‖\le\frac2n|S|K_A` (`symA_antisym`). Hence the frozen
comparison of `1+τ\,\mathrm{sym}(symA)` costs `τ(K(1/n+ε)+|S|K_A/n)` (`S00_frozen`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem sym_sub_le (A Sg : Matrix J J ℝ) :
    ‖(1/2:ℝ) • (A+Aᵀ)-Sg‖ ≤ ‖A-Sg‖+(1/2)*‖A-Aᵀ‖ := by
  have e : (1/2:ℝ) • (A+Aᵀ)-Sg=(A-Sg)-(1/2:ℝ) • (A-Aᵀ) := by
    rw [smul_add,smul_sub]; ext a b; simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]; norm_num

variable {ι : Type}

/-- **Only the `1/n` correction of `symA` is not symmetric.** -/
theorem symA_antisym {U : Matrix I I ℝ} (hU : Uᵀ=U) (ν : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ)
    {fE fO : ι → ℤ → Face M → ℝ} (hfE : ∀ i p x,fE i (-p) (-x)=fE i p x) (hfO : ∀ i p x,fO i (-p) (-x)=-fO i p x)
    (t : ℝ) {KA : ℝ} (hKA : ∀ i ∈ S,‖hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ KA) :
    ‖symA U ν S c d fE fO t-(symA U ν S c d fE fO t)ᵀ‖ ≤ 2*(S.card*KA)/n := by
  have e : symA U ν S c d fE fO t-(symA U ν S c d fE fO t)ᵀ=
      ∑ i ∈ S,(1/(n:ℝ)) • (hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
        (hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i))ᵀ) := by
    unfold symA
    rw [transpose_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [transpose_add,realMat_transpose hU (midK_transpose (hfE i)) (midK_transpose_neg (hfO i)),
      transpose_smul,smul_sub]
    abel
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hn : 0 ≤ (1/(n:ℝ)) := by positivity
  calc ∑ i ∈ S,‖(1/(n:ℝ)) • (hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
        (hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i))ᵀ)‖ ≤ ∑ _i ∈ S,(1/(n:ℝ))*(2*KA) := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_smul,Real.norm_of_nonneg hn]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hn
        rw [opn_tr]; linarith [hKA i hi]
    _ = 2*(S.card*KA)/n := by rw [sum_const,nsmul_eq_mul]; ring

/-- **The frozen comparison for the symmetrized weight without the boundary change**:
`‖\frac12(S+S^T)-\sum_rφ_rP_r‖\le τ(K(1/n+ε)+|S|K_A/n)` for `S=1+τ\,symA`. -/
theorem S00_frozen {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ K KA : ℝ,0 ≤ K ∧ 0 ≤ KA ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 →
    2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    (∀ i p x,fE i (-p) (-x)=fE i p x) → (∀ i p x,fO i (-p) (-x)=-fO i p x) →
    ∀ t ∈ Set.Icc 0 T0,∀ {τ : ℝ},0 ≤ τ →
    ‖(1/2:ℝ) • ((1+τ • symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t)+
        (1+τ • symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t)ᵀ)-
      ∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M hν) S fE fO r‖ ≤ τ*(K*(1/n+ε))+τ*(S.card*KA/n) := by
  obtain ⟨K,hK,hF⟩ := S0_frozen hν he00 S T0 hc A R
  obtain ⟨KA,hKA,hN⟩ := sym_norm hν he00 S T0 hc A R
  refine ⟨K,KA,hK,hKA,fun n M _ ε hε hs he hR fE fO hf hfE hfO t ht τ hτ => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hU : Uᵀ=U := energy_root_symm hν hε hs
  have h0 := hF n M ε hε hs he hR hf t ht hτ 0 0
  simp only [zero_smul,add_zero,abs_zero,norm_zero,mul_zero] at h0
  have ha := symA_antisym hU ν S c d hfE hfO t (hN n M ε hε hs he hR hf t ht).2
  refine (sym_sub_le _ _).trans ?_
  have e : (1+τ • symA U ν S c d fE fO t)-(1+τ • symA U ν S c d fE fO t)ᵀ=
      τ • (symA U ν S c d fE fO t-(symA U ν S c d fE fO t)ᵀ) := by
    rw [transpose_add,transpose_one,transpose_smul,smul_sub]; abel
  rw [e,norm_smul,Real.norm_of_nonneg hτ]
  have : (1/2)*(τ*‖symA U ν S c d fE fO t-(symA U ν S c d fE fO t)ᵀ‖) ≤ τ*(S.card*KA/n) := by
    have := mul_le_mul_of_nonneg_left ha hτ
    have e2 : τ*(2*(S.card*KA)/n)=2*(τ*(S.card*KA/n)) := by ring
    nlinarith
  linarith

end
end SlabHeat3D
