import SlabHeat3D.M4SelLevel
import SlabHeat3D.M4DescRead

/-!
# M4: the Gram operator on the selected drift

growing.tex, le:gr-identities, `nε⟨x,O_j𝖯_jZ⟩=0`, read by the test: the selected drift term of
`grade_same` is `3nεj!∑_th_t(E𝖯Z)_t` with the true Gram operator `E`. By its Taylor field
(`E=1-3ε∑𝖣+O(ε²r)`, `DiagonalGradeEstimate.taylor`, as in `desc_read`)
`∑_th_t(E𝖯Z)_t=⟨h,𝖯Z⟩-3ε⟨∑𝖣h,𝖯Z⟩` up to `√(∑h²)ε²r‖𝖯Z‖` (`sel_E`), `∑𝖣` symmetric
(`pairD_symm`). Both readings are of the form bounded by `sel_level`, the second with the test
`∑𝖣h` and the extra factor `ε`.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- `∑_{a<b}𝖣_{ab}` as an operator. -/
def apR {k : ℕ} (B : Matrix I I ℝ) : Ten J (k+1) →L[ℝ] Ten J (k+1) :=
  ∑ s : LegPair (k+1),pairD (fun i => energyPositionRow B i) (legOfPair s 0) (legOfPair s 1)

theorem apR_symm {k : ℕ} (B : Matrix I I ℝ) (K L : Ten J (k+1)) : ⟪apR B K, L⟫_ℝ=⟪K, apR B L⟫_ℝ := by
  simp only [apR,ContinuousLinearMap.coe_sum',Finset.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun s _ => pairD_symm _ (legOfPair_ne s) K L

theorem allPairs_ten {k : ℕ} (B : Matrix I I ℝ) (K : Ten J (k+1)) (a : Fin (k+1) → J) :
    allPairs B (cTen K) a=cTen (apR B K) a := by
  unfold allPairs
  rw [show cTen (apR B K) a=∑ s : LegPair (k+1),cTen (pairD (fun i => energyPositionRow B i)
      (legOfPair s 0) (legOfPair s 1) K) a by
    simp only [apR,ContinuousLinearMap.coe_sum',Finset.sum_apply]; exact cTen_sum _ _ a]
  exact sum_congr rfl fun s _ => twoLeg_ten B s K a

theorem re_cTen {k : ℕ} (h : SlotArray J k) (K : Ten J k) :
    (∑ t,h t*(cTen K t).re)=⟪(WithLp.toLp 2 h : Ten J k), K⟫_ℝ := by
  simp only [cTen,Complex.ofReal_re,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  exact sum_congr rfl fun t _ => mul_comm _ _

/-- **The Gram operator on the selected drift.** -/
theorem sel_E {ν g ε r : ℝ} {d : ℕ} {W0 : Matrix I I ℝ}
    {O : symmetricTensors J (d+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) (h : SlotArray J (d+1))
    (Z : Ten J (d+1)) (hZ : SlotSymmetric Z.ofLp)
    (hsel : ∀ p t,selectedDrift W0 W0⁻¹ (symC _ hZ).val (slotPerm p t)=selectedDrift W0 W0⁻¹ (symC _ hZ).val t) :
    |(∑ t,h t*((E ⟨selectedDrift W0 W0⁻¹ (symC _ hZ).val,hsel⟩).val t).re)-
        (⟪(WithLp.toLp 2 h : Ten J (d+1)), selR W0 W0⁻¹ Z⟫_ℝ-
          3*ε*⟪apR W0⁻¹ (WithLp.toLp 2 h : Ten J (d+1)), selR W0 W0⁻¹ Z⟫_ℝ)| ≤
      Real.sqrt (∑ t,h t^2)*(ε^2*r*‖selR W0 W0⁻¹ Z‖) := by
  set ys : symmetricTensors J (d+1) := ⟨selectedDrift W0 W0⁻¹ (symC _ hZ).val,hsel⟩
  set V := selR W0 W0⁻¹ Z
  have hys : ys.val=cTen V := by
    funext a
    show selectedDrift W0 W0⁻¹ (cTen Z) a=cTen V a
    rw [selected_ten]
    simp only [V,selR,ContinuousLinearMap.coe_sum',ContinuousLinearMap.coe_comp',Finset.sum_apply,
      Function.comp_apply,map_sum]
  set R := (E ys).val-ys.val+((3*ε:ℝ):ℂ) • allPairs W0⁻¹ ys.val
  have hR : cLength R ≤ ε^2*r*cLength ys.val := by
    have := hD.taylor ys
    simp only [R]; push_cast; exact this
  have hl : cLength ys.val=‖V‖ := by rw [hys]; exact cLength_cSlots V
  have eE : (E ys).val=cTen V+((-(3*ε):ℝ):ℂ) • cTen (apR W0⁻¹ V)+R := by
    have : allPairs W0⁻¹ ys.val=cTen (apR W0⁻¹ V) := by rw [hys]; funext a; exact allPairs_ten _ V a
    simp only [R]; rw [this,hys]; push_cast; rw [neg_smul]; abel
  have rw1 : (∑ t,h t*((E ys).val t).re)=⟪(WithLp.toLp 2 h : Ten J (d+1)), V⟫_ℝ-
      3*ε*⟪(WithLp.toLp 2 h : Ten J (d+1)), apR W0⁻¹ V⟫_ℝ+∑ t,h t*(R t).re := by
    rw [eE,← re_cTen,← re_cTen]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,mul_add,
      sum_add_distrib]
    rw [mul_sum,sub_eq_add_neg,← sum_neg_distrib]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  rw [rw1,apR_symm]
  have : ⟪(WithLp.toLp 2 h : Ten J (d+1)), V⟫_ℝ-3*ε*⟪(WithLp.toLp 2 h : Ten J (d+1)), apR W0⁻¹ V⟫_ℝ+
      ∑ t,h t*(R t).re-(⟪(WithLp.toLp 2 h : Ten J (d+1)), V⟫_ℝ-
        3*ε*⟪(WithLp.toLp 2 h : Ten J (d+1)), apR W0⁻¹ V⟫_ℝ)=∑ t,h t*(R t).re := by ring
  rw [this,← hl]
  exact (re_pair_le _ _).trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))

end
end SlabHeat3D

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor
open scoped InnerProductSpace
variable {n M : ℕ} [NeZero M]

/-- **The selected drift term of a grade** (`grade_full`'s `3nεj!∑h(E𝖯Z)`): by `sel_E` it is
the reading of `𝖯Z` against `h` and, with the factor `3ε`, against `∑𝖣h`, both bounded as in
`sel_level` (`S₁`, `S₂`), up to `3nεj!√(∑h²)ε²r‖𝖯Z‖`. -/
theorem sel_grade {ν g ε r : ℝ} {d : ℕ} {W0 : Matrix (Site n M) (Site n M) ℝ}
    {O : symmetricTensors (SlabCoord (Site n M)) (d+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) (h : SlotArray (SlabCoord (Site n M)) (d+1))
    (Z : Ten (SlabCoord (Site n M)) (d+1)) (hZ : SlotSymmetric Z.ofLp)
    (hsel : ∀ p t,selectedDrift W0 W0⁻¹ (symC _ hZ).val (slotPerm p t)=selectedDrift W0 W0⁻¹ (symC _ hZ).val t)
    {S1 S2 : ℝ}
    (h1 : |(n:ℝ)*ε*⟪(WithLp.toLp 2 h : Ten (SlabCoord (Site n M)) (d+1)), selR W0 W0⁻¹ Z⟫_ℝ| ≤ S1)
    (h2 : |(n:ℝ)*ε*⟪apR W0⁻¹ (WithLp.toLp 2 h : Ten (SlabCoord (Site n M)) (d+1)), selR W0 W0⁻¹ Z⟫_ℝ| ≤ S2) :
    |3*(n:ℝ)*ε*(((d+1).factorial:ℝ)*∑ t,h t*((E ⟨selectedDrift W0 W0⁻¹ (symC _ hZ).val,hsel⟩).val t).re)| ≤
      3*((d+1).factorial:ℝ)*(S1+3*|ε| *S2+|(n:ℝ)*ε| *(Real.sqrt (∑ t,h t^2)*(ε^2*r*‖selR W0 W0⁻¹ Z‖))) := by
  have he := sel_E hD h Z hZ hsel
  set A := ∑ t,h t*((E ⟨selectedDrift W0 W0⁻¹ (symC _ hZ).val,hsel⟩).val t).re
  set P1 := ⟪(WithLp.toLp 2 h : Ten (SlabCoord (Site n M)) (d+1)), selR W0 W0⁻¹ Z⟫_ℝ
  set P2 := ⟪apR W0⁻¹ (WithLp.toLp 2 h : Ten (SlabCoord (Site n M)) (d+1)), selR W0 W0⁻¹ Z⟫_ℝ
  set e := Real.sqrt (∑ t,h t^2)*(ε^2*r*‖selR W0 W0⁻¹ Z‖)
  have hf : (0:ℝ)<((d+1).factorial:ℝ) := by positivity
  have key : 3*(n:ℝ)*ε*(((d+1).factorial:ℝ)*A)=3*((d+1).factorial:ℝ)*((n:ℝ)*ε*P1-3*ε*((n:ℝ)*ε*P2)+
      (n:ℝ)*ε*(A-(P1-3*ε*P2))) := by ring
  rw [key,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3*((d+1).factorial:ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end SlabHeat3D
