import SlabHeat3D.FiniteFourthReturn
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def oneCoefficientOperator (U : Matrix I I ℝ) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  (energyDriftMatrix U)ᵀ.mulVecLin.toContinuousLinearMap

def oneCoefficientFlow (U : Matrix I I ℝ) (t : ℝ) :=
  NormedSpace.exp (t • oneCoefficientOperator U)

theorem one_coefficient_flow_derivative (U : Matrix I I ℝ) (v : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => oneCoefficientFlow U s v) ((energyDriftMatrix U)ᵀ *ᵥ oneCoefficientFlow U t v) t := by
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' (oneCoefficientOperator U) t).clm_apply (hasDerivAt_const t v)

def tensorFour {Z : Type*} (a b c d : Z → ℝ) (t : FourSlots Z) := a t.1.1*b t.1.2*c t.2.1*d t.2.2

theorem fourth_generator_tensor_four (U : Matrix I I ℝ) (a b c d : J → ℝ) :
    let L := fun z => (energyDriftMatrix U)ᵀ *ᵥ z
    fourthHarmonicGenerator U (tensorFour a b c d)=
      tensorFour (L a) b c d+tensorFour a (L b) c d+tensorFour a b (L c) d+tensorFour a b c (L d) := by
  intro L; funext t; rcases t with ⟨⟨i,j⟩,k,l⟩
  dsimp [fourthHarmonicGenerator,firstCoefficientLeg,rotatedCoefficientLeg,fourRot2,fourRot3,rotateFour,tensorFour,L,mulVec,dotProduct]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _; ring

private theorem flow_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {f : ℝ → E} (h : ∀ t,HasDerivAt f (L (f t)) t) (T : ℝ) :
    NormedSpace.exp (T • L) (f 0)=f T := by
  let w := fun s : ℝ => NormedSpace.exp ((T-s) • L) (f s)
  have z (s : ℝ) : HasDerivAt w 0 s := by
    have ht : HasDerivAt (fun u : ℝ => T-u) (-1) s := by simpa using (hasDerivAt_id' s).const_sub T
    have ha := ((hasDerivAt_exp_smul_const L (T-s)).scomp s ht).clm_apply (h s)
    simpa [w,Function.comp_def,ContinuousLinearMap.mul_apply] using ha
  have eq := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt) (fun s => (z s).deriv) 0 T
  simpa [w] using eq

/-- Exact factorization of the finite slab four-leg exponential on
elementary tensors. The one-leg flow is covariant and has both face dampers. -/
theorem fourth_flow_tensor_four (U : Matrix I I ℝ) (a b c d : J → ℝ) (T : ℝ) :
    let S := oneCoefficientFlow U T
    fourthHarmonicFlow U T (tensorFour a b c d)=tensorFour (S a) (S b) (S c) (S d) := by
  let S := oneCoefficientFlow U
  let f := fun s => tensorFour (S s a) (S s b) (S s c) (S s d)
  have h (s : ℝ) : HasDerivAt f (fourthHarmonicOperator U (f s)) s := by
    rw [fourth_harmonic_operator_apply]; dsimp only [f]; rw [fourth_generator_tensor_four]
    apply hasDerivAt_pi.mpr; intro i
    have part (v : J → ℝ) (j : J) : HasDerivAt (fun t => S t v j) (((energyDriftMatrix U)ᵀ *ᵥ (S s v)) j) s :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt s (one_coefficient_flow_derivative U v s)
    convert (((part a i.1.1).mul (part b i.1.2)).mul (part c i.2.1)).mul (part d i.2.2) using 1
    dsimp [tensorFour]; ring
  have eq := flow_unique (fourthHarmonicOperator U) h T
  simpa [f,S,oneCoefficientFlow,fourthHarmonicFlow] using eq

end
end SlabHeat3D
