import SlabHeat3D.FourthHarmonicFlow

namespace SlabHeat3D
open Matrix MeasureTheory
open scoped Matrix BigOperators Interval
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T₄" => FourSlots J → ℝ

private def cycleOp : (T₄) →L[ℝ] (T₄) :=
  LinearMap.toContinuousLinearMap { toFun := fun F => F ∘ rotateFour, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem cycle_commutes (U : Matrix I I ℝ) : Commute cycleOp (fourthHarmonicOperator U) := by
  apply ContinuousLinearMap.ext; intro F; funext t
  rcases t with ⟨⟨a,b⟩,c,d⟩
  change fourthHarmonicGenerator U F ((b,c),(d,a))=fourthHarmonicGenerator U (F ∘ rotateFour) ((a,b),(c,d))
  dsimp [fourthHarmonicGenerator,firstCoefficientLeg,rotatedCoefficientLeg,fourRot2,fourRot3,rotateFour]
  ring

theorem fourth_flow_preserves_cycle (U : Matrix I I ℝ) (F : T₄) (hf : ∀ t,F (rotateFour t)=F t) (s : ℝ) (t : FourSlots J) :
    fourthHarmonicFlow U s F (rotateFour t)=fourthHarmonicFlow U s F t := by
  have h := ((cycle_commutes U).smul_right s).exp_right.eq
  have e : cycleOp F=F := funext hf
  have a := congrArg (fun L : (T₄) →L[ℝ] (T₄) => L F) h
  change cycleOp (fourthHarmonicFlow U s F)=fourthHarmonicFlow U s (cycleOp F) at a
  rw [e] at a
  exact congrFun a t

theorem energy_R2_cycle (A : Matrix I I ℝ) (C : Matrix J J ℝ) (t : FourSlots J) :
    energyR2 A C (rotateFour t)=energyR2 A C t := by
  rcases t with ⟨⟨a,b⟩,c,d⟩
  dsimp only [energyR2,rotateFour,Equiv.coe_fn_mk]; ring

private theorem adjoint_cont (A : Matrix I I ℝ) {f : ℝ → (T₄)} (hf : Continuous f) (a b : J) :
    Continuous (fun t => energyR2Adjoint A (f t) a b) := by
  have e (d : J) (i : I) : Continuous (fun t => threePositionContraction A (f t) d i) := by
    unfold threePositionContraction; fun_prop
  have c (i j : J) : Continuous (fun t => momentumColumnReturn A (f t) i j) := by
    cases j with
    | inl k => exact continuous_const
    | inr k => exact e i k
  exact continuous_const.mul ((c a b).add (c b a))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- The actual tensor return tested against symmetric quadratic coefficients.
The time window is the original microscopic interval [0,n]. -/
theorem physical_fourth_return_pairing (X Y : Matrix J J ℝ) (hx : ∀ a b,X a b=X b a) :
    quadraticTensorPair X (physicalFourthReturn hν hg hε hs Y)=
      ∫ t in (0:ℝ)..(n:ℝ),fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y)) := by
  let f := fun t => fourthHarmonicFlow U t (energyR2 U⁻¹ Y)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (fourth_harmonic_flow_derivative U _ t).continuousAt)
  have ec (t : ℝ) := physical_R2_tensor_adjoint U⁻¹ X (f t) hx
    (fourth_flow_preserves_cycle U _ (energy_R2_cycle U⁻¹ Y) t)
  change _=∫ t in (0:ℝ)..(n:ℝ),fourthTensorPair (energyR2 U⁻¹ X) (f t)
  simp_rw [ec]
  unfold quadraticTensorPair physicalFourthReturn
  rw [intervalIntegral.integral_const_mul]
  congr 1
  let z := fun a b t => X a b*energyR2Adjoint U⁻¹ (f t) a b
  have hc (a b) : Continuous (z a b) := continuous_const.mul (adjoint_cont _ hf a b)
  have inn (a : J) : (∫ t in (0:ℝ)..(n:ℝ),∑ b,z a b t)=∑ b,∫ t in (0:ℝ)..(n:ℝ),z a b t :=
    intervalIntegral.integral_finset_sum (fun b _ => (hc a b).intervalIntegrable _ _)
  change _=∫ t in (0:ℝ)..(n:ℝ),∑ a,∑ b,z a b t
  rw [intervalIntegral.integral_finset_sum (fun a _ => (continuous_finset_sum _ (fun b _ => hc a b)).intervalIntegrable _ _)]
  simp_rw [inn,z,intervalIntegral.integral_const_mul]; rfl

/-- Finite-time bound. The factor n is explicit and supplies no uniform scattering estimate. -/
theorem physical_fourth_return_diagonal_bound (C : Matrix J J ℝ) (hc : ∀ a b,C a b=C b a) :
    |quadraticTensorPair C (physicalFourthReturn hν hg hε hs C)|≤
      (n:ℝ)*((48/ν^6)*((Nat.factorial 2:ℝ)*quadraticCoeffSq C)) := by
  let R := energyR2 U⁻¹ C
  let f := fun t => fourthHarmonicFlow U t R
  have h (t : ℝ) (ht : 0≤t) : |fourthTensorPair R (f t)|≤(Nat.factorial 4 : ℝ)*quarticCoeffSq R := by
    have he := physical_fourth_flow_contraction hν hg hε hs R ht
    rw [fourth_harmonic_flow_zero] at he
    change (∑ a,(f t a)^2)≤∑ a,R a^2 at he
    have e (a : FourSlots J) : |R a*f t a|≤(R a^2+(f t a)^2)/2 := by
      rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (R a+f t a),sq_nonneg (R a-f t a)]
    have b := (Finset.abs_sum_le_sum_abs (fun a => R a*f t a) Finset.univ).trans (Finset.sum_le_sum (fun a _ => e a))
    rw [←Finset.sum_div,Finset.sum_add_distrib] at b
    unfold fourthTensorPair; rw [abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.factorial 4 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _≤∑ a,R a^2
    linarith only [he,b]
  rw [physical_fourth_return_pairing hν hg hε hs C C hc]
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(n:ℝ))
    (f:=fun t => fourthTensorPair R (f t)) (fun t ht => by
      rw [Real.norm_eq_abs]; exact h t (Set.uIoc_of_le hn ▸ ht).1.le)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hn,mul_comm] at b
  exact b.trans (mul_le_mul_of_nonneg_left (physical_R2_factorial_bound hν hg hε hs C) hn)

end
end SlabHeat3D
