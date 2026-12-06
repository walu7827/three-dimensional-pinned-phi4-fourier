import SlabHeat3D.Cross198Column
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "X" => ComplexSlots J 6
local notation "C₆" => topColumns J 6
local notation "C₅" => principalRows J (show 5≤6 by decide)
local notation "T" => DegreeIndex J 5
local notation "Z₅" => symmetricDegrees J 5
local notation "F₅" => lowGramColumn (n:=n) (M:=M) (L:=5) (k:=6) p hg he hs
local notation "G₅" => actualDegreeGram (n:=n) (M:=M) (L:=5) p hg he hs
local notation "D" => fun k : ℕ => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)
local notation "O" => physicalGrade p hg he U
local notation "r₄" => fun K : X => (-120*(ε:ℂ)) • return197 U false (Equiv.refl _) K

private theorem across198 {A B : Type*} [Fintype A] [Fintype B]
    {x : A → ℂ} {y : B → ℂ} {r : ℝ} (hr : 0≤r)
    (h : (∑ i,‖x i‖^2)≤r^2*(∑ j,‖y j‖^2)) : cLength x≤r*cLength y := by
  simpa only [cLength,cMass,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr] using Real.sqrt_le_sqrt h

theorem cross_bound198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) :
    cLength ((F₅ (factorialInput K)).val-fourth198 (r₄ K))≤
      ε^2*D 6*cLength (factorialInput K) := by
  have h := gram_restrict_bound _ (degree_gram_taylor (n:=n) (M:=M) (L:=6) p hg he hs)
    C₅ C₆ (factorialInput K)
  have z (a : T) (d : Fin 6 → J) : degreeGram U ρ (C₅ a) (C₆ d)=0 := by
    change energyAppellGram U ρ a.2 d / gramScale a.1.val 6=0
    rw [harmonic_unequal_entry p hg he hs _ _ (ne_of_lt a.1.isLt),zero_div]
  simp only [z,sub_zero,Complex.ofReal_sub,sub_mul,sum_sub_distrib,column198 p hg he hs K hk] at h
  apply across198 (by positivity)
  exact h

theorem gram_error198 (z : Z₅) :
    cLength ((G₅ z).val-z.val)≤ε*D 5*cLength z.val := by
  have h := array_bound_complex (degree_gram_difference (L:=5) p hg he hs) z.val
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,
    harmonic_degree_identity p hg he hs z.val z.property] at h
  exact coeff_of_square (by positivity) h

/-- Solve the true normal equations simultaneously through degree five.
The difference from the single degree-four insertion costs two powers
of epsilon, including the inverse correction. -/
theorem projection198 (small : ε*D 5≤1/2)
    (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) :
    ∃ z : Z₅,energyAppellTensor U γ K-O K=lowerEvaluation U γ z.val ∧
      cLength z.val≤2*(ε*D 6)*cLength (factorialInput K) ∧
      cLength (z.val-fourth198 (r₄ K))≤
        ε^2*(D 6+2*D 5*D 6)*cLength (factorialInput K) := by
  obtain ⟨B,right,_,bound⟩ := actual_gram_inverse (n:=n) (M:=M) p hg he hs small
  let z := B (F₅ (factorialInput K))
  have eq : G₅ z=F₅ (factorialInput K) := right _
  have norm : cLength z.val≤2*(ε*D 6)*cLength (factorialInput K) := by
    have l := low_gram_column_bound p hg he hs (by decide : 5<6) (factorialInput K)
      (by intro σ a; simp only [factorialInput,hk])
    have b := bound (F₅ (factorialInput K))
    apply across198 (by positivity)
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num,mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left l (by norm_num))
  refine ⟨z,?_,norm,?_⟩
  · rw [physical_grade_eq p hg he (grade_by_inverse p hg he hs B right K),sub_sub_cancel]
  have e := gram_error198 p hg he hs z
  rw [eq] at e
  let y := (F₅ (factorialInput K)).val
  let t := fourth198 (r₄ K)
  rw [show z.val-t=(y-t)-(y-z.val) by abel]
  refine (coeff_sub _ _).trans ((add_le_add (cross_bound198 p hg he hs K hk)
    (e.trans (mul_le_mul_of_nonneg_left norm (by positivity)))).trans_eq ?_)
  ring

end
end SlabHeat3D.EulerSum
