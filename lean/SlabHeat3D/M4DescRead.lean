import SlabHeat3D.M4TestObs

/-!
# M4: the descent reading of a level

growing.tex, le:gr-identities, second line, read by the test: the descent term of level `i`
(`level_split`) is `nε j!⟨𝖱h,EZ⟩` with the true Gram operator at the level's degree `j`. By the
Taylor field of `E` (`E=1-3ε∑𝖣+O(ε²)`, `DiagonalGradeEstimate.taylor`) and the coefficient
adjointness of rise and descent (`rise_work_fact`),
`nε j!⟨𝖱h,EZ⟩=-(j-2)!⟨nε𝖣^↓Z,h⟩-3nε²j!⟨𝖱h,∑𝖣Z⟩` up to `nεj!√(∑(𝖱h)²)ε²r|Z|` (`desc_read`).
The first term is what `desc_rec_all` turns into `b_0(j-2)!⟨T_{\rm ret}Z_{i-1},h⟩`; the second
reads two legs at a site (the separated-input error).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **The descent reading of a level.** -/
theorem desc_read {ν g ε r : ℝ} {d : ℕ} {W0 A : Matrix I I ℝ}
    {O : symmetricTensors J (d+2+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) (h : SlotArray J (d+1))
    (Z : Ten J (d+3)) (hZ : SlotSymmetric Z.ofLp) (c : ℝ) :
    |c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((E (symC _ hZ)).val t).re)-
        (-(((d+1).factorial:ℝ)*⟪c • descL A d Z,(WithLp.toLp 2 h : Ten J (d+1))⟫_ℝ)-
          3*ε*(c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((allPairs W0⁻¹ (symC _ hZ).val) t).re)))| ≤
      |c| *(((d+3).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise A h t^2)*(ε^2*r*cLength (symC _ hZ).val))) := by
  set K := symC _ hZ
  set R := (E K).val-K.val+((3*ε:ℝ):ℂ) • allPairs W0⁻¹ K.val
  have hR : cLength R ≤ ε^2*r*cLength K.val := by
    have := hD.taylor K
    simp only [R]; push_cast; exact this
  have eE : (E K).val=K.val+((-(3*ε):ℝ):ℂ) • allPairs W0⁻¹ K.val+R := by
    simp only [R]; push_cast; rw [neg_smul]; abel
  have rw1 : (∑ t,slotRaise A h t*((E K).val t).re)=(∑ t,slotRaise A h t*Z.ofLp t)-
      3*ε*(∑ t,slotRaise A h t*((allPairs W0⁻¹ K.val) t).re)+∑ t,slotRaise A h t*(R t).re := by
    rw [eE]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,mul_add,
      sum_add_distrib,K,symC,cSlots,Complex.ofReal_re]
    rw [mul_sum,sub_eq_add_neg,← sum_neg_distrib]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  have adj : ((d+3).factorial:ℝ)*(∑ t,slotRaise A h t*Z.ofLp t)=
      -(((d+1).factorial:ℝ)*⟪descL A d Z,(WithLp.toLp 2 h : Ten J (d+1))⟫_ℝ) := by
    have := rise_work_fact A d (WithLp.toLp 2 h) Z 1
    rw [one_smul] at this
    have e : ⟪Z,riseL A d (WithLp.toLp 2 h)⟫_ℝ=∑ t,slotRaise A h t*Z.ofLp t := by
      simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
      exact sum_congr rfl fun t _ => rfl
    rw [e] at this; rw [this]; ring
  have key : c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((E K).val t).re)-
      (-(((d+1).factorial:ℝ)*⟪c • descL A d Z,(WithLp.toLp 2 h : Ten J (d+1))⟫_ℝ)-
        3*ε*(c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((allPairs W0⁻¹ K.val) t).re)))=
      c*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*(R t).re) := by
    rw [rw1,inner_smul_left,RCLike.conj_to_real]
    have := adj
    linear_combination c*this
  rw [key,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<((d+3).factorial:ℝ))]
  gcongr
  exact (re_pair_le _ _).trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))

end
end SlabHeat3D
