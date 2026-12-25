import SlabHeat3D.M4GradeIns

/-!
# M4: the descent part of a test grade

growing.tex, le:gr-identities line 2 read by the test: the descent of level `i`, read at the
grade of level `i-1` (`desc_read`), is `-(j-2)!⟨nε𝖣^↓Z_i,h⟩` plus the two-leg term. With the
second line (`desc_rec_all`: `nε𝖣^↓Z_i+b_0T_{\rm ret}Z_{i-1}` small) and the near-identity Gram
reading (`testF_near`), it is `b_0(j-2)!\,φ(T_{\rm ret}Z_{i-1})` (`grade_desc`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **The test functional is the real pairing up to the Gram correction.** -/
theorem testF_near {ν g ε r : ℝ} (hεr : 0 ≤ ε*r) {k : ℕ} {W0 : Matrix I I ℝ}
    {O : symmetricTensors J (k+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) {h : SlotArray J (k+1)} (hh : SlotSymmetric h) (W : Ten J (k+1)) :
    |testF E h W-⟪W,(WithLp.toLp 2 h : Ten J (k+1))⟫_ℝ| ≤ Real.sqrt (∑ t,h t^2)*(ε*r*‖W‖) := by
  set K := symC _ (slot_sym_symmetric W.ofLp)
  have key : ∀ p : Equiv.Perm (Fin (k+1)),(∑ t,h t*W.ofLp (slotPerm p t))=∑ t,h t*W.ofLp t := fun p => by
    have : ∀ t,h t*W.ofLp (slotPerm p t)=(fun u => h u*W.ofLp u) (slotPerm p t) := fun t => by
      simp only; rw [hh p t]
    simp_rw [this]
    exact Equiv.sum_comp (slotPerm p) (fun u : Fin (k+1) → J => h u*W.ofLp u)
  have e1 : ⟪W,(WithLp.toLp 2 h : Ten J (k+1))⟫_ℝ=∑ t,h t*(K.val t).re := by
    have hf : (0:ℝ)<((k+1).factorial:ℝ) := by exact_mod_cast (k+1).factorial_pos
    have e2 : (∑ t,h t*(K.val t).re)=∑ t,h t*slotSym W.ofLp t := by
      simp only [K,symC,cSlots,Complex.ofReal_re]
    rw [e2]
    simp only [slotSym,mul_div_assoc',← sum_div,mul_sum]
    rw [sum_comm]
    simp_rw [key]
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hf.ne']
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  rw [testF_apply,e1]
  refine (gram_near_pair hD h K).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hK : cLength K.val ≤ ‖W‖ := by
    have : K.val=cSlots (symL _ W).ofLp := rfl
    rw [this,cLength_cSlots]; exact norm_symL_le _ W
  exact mul_le_mul_of_nonneg_left hK hεr

theorem norm_toLp_h {k : ℕ} (h : SlotArray J k) : ‖(WithLp.toLp 2 h : Ten J k)‖=Real.sqrt (∑ t,h t^2) := by
  rw [EuclideanSpace.norm_eq]; simp

/-- **The descent part of a test grade.** -/
theorem grade_desc {ν g ε r r' b0 c : ℝ} (hεr : 0 ≤ ε*r) {d : ℕ} {W0 W1 A : Matrix I I ℝ}
    {O : symmetricTensors J (d+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q)
    {O' : symmetricTensors J (d+2+1) →ₗ[ℂ] (Phase n M → ℂ)} {E' Q'}
    (hD' : DiagonalGradeEstimate W1 ν g ε r' O' E' Q')
    {h : SlotArray J (d+1)} (hh : SlotSymmetric h) (Zh : Ten J (d+3)) (hZh : SlotSymmetric Zh.ofLp)
    (Zl : Ten J (d+1)) (Tr : Ten J (d+1) →L[ℝ] Ten J (d+1)) {eD : ℝ}
    (hdesc : ‖c • descL A d Zh+b0 • Tr Zl‖ ≤ eD) :
    |c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((E' (symC _ hZh)).val t).re)-
        (b0*((d+1).factorial:ℝ)*testF E h (Tr Zl)-
          3*ε*(c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((allPairs W1⁻¹ (symC _ hZh).val) t).re)))| ≤
      |c| *(((d+3).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise A h t^2)*(ε^2*r'*cLength (symC _ hZh).val)))+
        ((d+1).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*eD)+
        |b0| *((d+1).factorial:ℝ)*(Real.sqrt (∑ t,h t^2)*(ε*r*‖Tr Zl‖)) := by
  have dr := desc_read (A:=A) hD' h Zh hZh c
  set X := c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((E' (symC _ hZh)).val t).re)
  set P2 := 3*ε*(c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((allPairs W1⁻¹ (symC _ hZh).val) t).re))
  set hv : Ten J (d+1) := WithLp.toLp 2 h
  set f1 : ℝ := ((d+1).factorial:ℝ)
  have hf : 0<f1 := by positivity
  have split : ⟪c • descL A d Zh,hv⟫_ℝ=⟪c • descL A d Zh+b0 • Tr Zl,hv⟫_ℝ-b0*⟪Tr Zl,hv⟫_ℝ := by
    simp only [inner_add_left,real_inner_smul_left]; ring
  have i1 : |⟪c • descL A d Zh+b0 • Tr Zl,hv⟫_ℝ| ≤ Real.sqrt (∑ t,h t^2)*eD := by
    have hn : ‖hv‖=Real.sqrt (∑ t,h t^2) := norm_toLp_h h
    rw [← hn,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdesc (norm_nonneg _))
  have i2 := testF_near hεr hD hh (Tr Zl)
  have key : X-(b0*f1*testF E h (Tr Zl)-P2)=(X-(-(f1*⟪c • descL A d Zh,hv⟫_ℝ)-P2))-
      f1*⟪c • descL A d Zh+b0 • Tr Zl,hv⟫_ℝ-b0*f1*(testF E h (Tr Zl)-⟪Tr Zl,hv⟫_ℝ) := by
    rw [split]; ring
  rw [key]
  have t1 : |f1*⟪c • descL A d Zh+b0 • Tr Zl,hv⟫_ℝ| ≤ f1*(Real.sqrt (∑ t,h t^2)*eD) := by
    rw [abs_mul,abs_of_pos hf]; exact mul_le_mul_of_nonneg_left i1 hf.le
  have t2 : |b0*f1*(testF E h (Tr Zl)-⟪Tr Zl,hv⟫_ℝ)| ≤ |b0| *f1*(Real.sqrt (∑ t,h t^2)*(ε*r*‖Tr Zl‖)) := by
    rw [abs_mul,abs_mul,abs_of_pos hf]
    exact mul_le_mul_of_nonneg_left i2 (by positivity)
  set a1 := X-(-(f1*⟪c • descL A d Zh,hv⟫_ℝ)-P2)
  set a2 := f1*⟪c • descL A d Zh+b0 • Tr Zl,hv⟫_ℝ
  set a3 := b0*f1*(testF E h (Tr Zl)-⟪Tr Zl,hv⟫_ℝ)
  calc |a1-a2-a3| ≤ |a1|+|a2|+|a3| := by
        have h1 := abs_sub (a1-a2) a3; have h2 := abs_sub a1 a2; linarith
    _ ≤ _ := by gcongr

end
end SlabHeat3D
