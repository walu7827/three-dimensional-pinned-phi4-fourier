import SlabHeat3D.M4GradedEq
import SlabHeat3D.M4GradedBound
import SlabHeat3D.M4Graded

/-!
# M4: the norms of the coefficients `x_j`

growing.tex, proof of le:gr-weak: "Let `E_i` … bound the Gram, inverse Gram
and action constants". With the Gram pairing of le:graded
(`real_gram_pair`, `‖O_ja‖²=j!∑a·Re(Ma)`) and `‖Ma-a‖≤εr‖a‖`, `εr≤1/2`:
`‖a‖≤√2‖O_ja‖` (`coef_norm_le`). The grade projections have norm at most
one (`chainP_norm_le`), so `‖x_j‖≤√2‖x‖` (`grade_coef_le`).
-/

namespace SlabHeat3D
open MeasureTheory Finset Function SlabHeat3D.FiniteMin
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

section chain
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {U : ℕ → Submodule ℝ V}

/-- A grade projection has norm at most one. -/
theorem chainP_norm_le (hU : Monotone U) (i : ℕ) (x : V) : ‖chainP U i x‖ ≤ ‖x‖ := by
  have e : ⟪chainP U i x,chainP U i x⟫_ℝ=⟪chainP U i x,x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,chainP_adjoint,← ContinuousLinearMap.comp_apply,
      chainP_idem hU]
  have h : ‖chainP U i x‖^2 ≤ ‖chainP U i x‖*‖x‖ := by
    rw [← real_inner_self_eq_norm_sq,e]; exact real_inner_le_norm _ _
  by_cases h0 : ‖chainP U i x‖=0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0<‖chainP U i x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith
end chain

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "GR" => grV (n:=n) (M:=M) hν hg he

include hν hg he in
/-- **The inverse Gram bound on real slot arrays**: `‖a‖≤√2‖O_ja‖` when `εr≤1/2`. -/
theorem coef_norm_le {i : ℕ} {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q) (hεr : ε*r ≤ 1/2)
    {a : SlotArray J (2*i+2)} (ha : SlotSymmetric a) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (2*i+2) → J))‖ ≤
      Real.sqrt 2*‖(slotObservable hν hg he (d:=2*i) U a).val‖ := by
  set N := ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (2*i+2) → J))‖
  set Oa := (slotObservable hν hg he (d:=2*i) U a).val
  have hg2 := real_gram_pair hν hg he hD ha ha
  set Z := (E (symC a ha)).val
  have hS : ∑ t,a t*(Z t).re=⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (2*i+2) → J)),reVec Z⟫_ℝ := by
    rw [reVec,inner_toLp]
  have hnear : ‖reVec Z-WithLp.toLp 2 a‖ ≤ ε*r*N := by
    refine (reVec_sub_le Z a).trans ?_
    have := hD.near (symC a ha)
    have e1 : (fun t => Z t-(a t:ℂ))=(E (symC a ha)).val-(symC a ha).val := by
      funext t; simp [Z,symC,cSlots]
    have e2 : (symC a ha).val=fun t => (a t:ℂ) := rfl
    rw [e1]; rw [e2,cLength_ofReal] at this; exact this
  have hlow : N^2/2 ≤ ∑ t,a t*(Z t).re := by
    rw [hS]
    have d : reVec Z=WithLp.toLp 2 a+(reVec Z-WithLp.toLp 2 a) := by abel
    rw [d,inner_add_right,real_inner_self_eq_norm_sq]
    have c := real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (2*i+2) → J)) (reVec Z-WithLp.toLp 2 a)
    have c' := neg_le_of_abs_le (abs_real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (2*i+2) → J))
      (reVec Z-WithLp.toLp 2 a))
    have hN : 0 ≤ N := norm_nonneg _
    have : N*‖reVec Z-WithLp.toLp 2 a‖ ≤ N*(ε*r*N) := mul_le_mul_of_nonneg_left hnear hN
    nlinarith
  have hf : (1:ℝ) ≤ (2*i+2).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hS0 : 0 ≤ ∑ t,a t*(Z t).re := le_trans (by positivity) hlow
  have h2 : N^2 ≤ (Real.sqrt 2*‖Oa‖)^2 := by
    have hO : ‖Oa‖^2=((2*i+2).factorial:ℝ)*∑ t,a t*(Z t).re := by
      rw [← real_inner_self_eq_norm_sq]; exact hg2
    rw [mul_pow,Real.sq_sqrt (by norm_num),hO]
    nlinarith
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- The grades of `V_{d_*}` have norm at most that of the test. -/
theorem grV_norm_le (m : ℕ) (i : Fin (m+2)) (x : PS (2*(m+1))) :
    ‖((GR m i x : PS (2*(m+1))) : H)‖ ≤ ‖x‖ :=
  chainP_norm_le (degChain_mono (n:=n) (M:=M) hν hg he (2*(m+1))) i x

end

end SlabHeat3D
