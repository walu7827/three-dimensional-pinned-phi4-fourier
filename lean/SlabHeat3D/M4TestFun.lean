import SlabHeat3D.M4DiagRead
import SlabHeat3D.M4OldPart

/-!
# M4: the test grade as a linear functional on real tensors

growing.tex, le:gr-loc and le:gr-identities, read the trial tensors through the test
`x↦⟨x,O_j·⟩`. On a degree `j` grade this is `W↦j!⟨h,E\,\mathrm{Sym}W⟩` with the true Gram
operator `E` and the test coefficients `h` (`testF`): a continuous linear functional on `Ten J j`,
equal to the reading of `level_split` on symmetric tensors (`testF_sym`), with
`|testF W|≤√(∑h²)(1+εr)‖W‖` (`testF_le`). This is the functional `φ` of `gr_loc_second`.
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

omit [NeZero M] in
theorem slotSym_of_symm {d : ℕ} {a : SlotArray J d} (ha : SlotSymmetric a) : slotSym a=a := by
  funext t
  have hf : (0:ℝ)<(d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  simp only [slotSym,ha _ t,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem cLength_cSlots {d : ℕ} (W : Ten J d) : cLength (cSlots W.ofLp)=‖W‖ := by
  rw [EuclideanSpace.norm_eq,cLength,cMass]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp [cSlots]

/-- **The test grade as a functional**: `W↦⟨h,E\,\mathrm{Sym}W⟩`. -/
def testF {k : ℕ} (E : symmetricTensors J (k+1) ≃ₗ[ℂ] symmetricTensors J (k+1)) (h : (Fin (k+1) → J) → ℝ) :
    Ten J (k+1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => ∑ t,h t*((E (symC _ (slot_sym_symmetric W.ofLp))).val t).re
      map_add' := fun V W => by
        have e : symC _ (slot_sym_symmetric (V+W).ofLp)=symC _ (slot_sym_symmetric V.ofLp)+
            symC _ (slot_sym_symmetric W.ofLp) := by
          apply Subtype.ext; funext t
          simp [symC,cSlots,slotSym,sum_add_distrib,add_div]
        rw [e,map_add]
        simp only [Submodule.coe_add,Pi.add_apply,Complex.add_re,mul_add,sum_add_distrib]
      map_smul' := fun c W => by
        have e : symC _ (slot_sym_symmetric (c • W).ofLp)=(c:ℂ) • symC _ (slot_sym_symmetric W.ofLp) := by
          apply Subtype.ext; funext t
          simp only [symC,cSlots,slotSym,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Submodule.coe_smul_of_tower,
            Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
          rw [← mul_sum,mul_div_assoc]
        rw [e,map_smul]
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,RingHom.id_apply,
          mul_sum]
        exact sum_congr rfl fun _ _ => by ring }

theorem testF_apply {k : ℕ} (E : symmetricTensors J (k+1) ≃ₗ[ℂ] symmetricTensors J (k+1))
    (h : (Fin (k+1) → J) → ℝ) (W : Ten J (k+1)) :
    testF E h W=∑ t,h t*((E (symC _ (slot_sym_symmetric W.ofLp))).val t).re := rfl

/-- On a symmetric tensor the functional is the reading of `level_split`. -/
theorem testF_sym {k : ℕ} (E : symmetricTensors J (k+1) ≃ₗ[ℂ] symmetricTensors J (k+1))
    (h : (Fin (k+1) → J) → ℝ) (W : Ten J (k+1)) (hW : SlotSymmetric W.ofLp) :
    testF E h W=∑ t,h t*((E (symC _ hW)).val t).re := by
  rw [testF_apply]
  have : symC _ (slot_sym_symmetric W.ofLp)=symC _ hW := by
    apply Subtype.ext; funext t; simp only [symC,cSlots,slotSym_of_symm hW]
  rw [this]

/-- **The functional is bounded**: `|⟨h,E\,\mathrm{Sym}W⟩|≤√(∑h²)(1+εr)‖W‖`. -/
theorem testF_le {ν g ε r : ℝ} (hεr : 0 ≤ ε*r) {k : ℕ} {W0 : Matrix I I ℝ}
    {O : symmetricTensors J (k+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) (h : (Fin (k+1) → J) → ℝ) (W : Ten J (k+1)) :
    |testF E h W| ≤ Real.sqrt (∑ t,h t^2)*(1+ε*r)*‖W‖ := by
  rw [testF_apply]
  set K := symC _ (slot_sym_symmetric W.ofLp)
  refine (re_pair_le h _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have split : (E K).val=K.val+((E K).val-K.val) := by abel
  rw [split]
  refine (coeff_add _ _).trans ?_
  have hn := hD.near K
  have hK : cLength K.val ≤ ‖W‖ := by
    have : K.val=cSlots (symL _ W).ofLp := rfl
    rw [this,cLength_cSlots]; exact norm_symL_le _ W
  have h0 : 0 ≤ cLength K.val := Real.sqrt_nonneg _
  nlinarith

end
end SlabHeat3D
