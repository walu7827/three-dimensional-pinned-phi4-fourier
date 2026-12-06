import SlabHeat3D.FourLegFactorization
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {Z : Type*} [Fintype Z]
def legMass (z : Z → ℝ) := ∑ i,z i^2
def legLength (z : Z → ℝ) := Real.sqrt (legMass z)
theorem leg_mass_nonneg (z : Z → ℝ) : 0≤legMass z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem leg_length_sq (z : Z → ℝ) : legLength z^2=legMass z := Real.sq_sqrt (leg_mass_nonneg _)
theorem abs_leg_dot_le (z w : Z → ℝ) : |z ⬝ᵥ w|≤legLength z*legLength w := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [abs_mul,sq_abs,legLength,legMass] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |z i|) (fun i => |w i|)

theorem leg_length_bound {Z' : Type*} [Fintype Z'] {v : Z → ℝ} {w : Z' → ℝ} {L : ℝ} (hL : 0≤L)
    (h : legMass v≤L^2*legMass w) : legLength v≤L*legLength w := by
  apply Real.sqrt_le_iff.mpr; exact ⟨mul_nonneg hL (Real.sqrt_nonneg _),by rwa [mul_pow,leg_length_sq]⟩

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem physical_one_coefficient_mass (v : J → ℝ) {t : ℝ} (ht : 0≤t) :
    legMass (oneCoefficientFlow U t v)≤legMass v := by
  let f := fun s => oneCoefficientFlow U s v
  let B := energyDriftMatrix U
  have h (s : ℝ) : HasDerivAt (fun r => legMass (f r)) (2*(f s ⬝ᵥ (Bᵀ *ᵥ f s))) s := by
    have coord (j : J) : HasDerivAt (fun r => f r j) ((Bᵀ *ᵥ f s) j) s :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt s (one_coefficient_flow_derivative U v s)
    have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (coord j).pow 2)
    convert hh using 1
    change 2*(∑ j,f s j*(Bᵀ *ᵥ f s) j)=∑ j,2*(f s j)^1*(Bᵀ *ᵥ f s) j
    simp only [pow_one,mul_assoc,←Finset.mul_sum]
  have non (z : J → ℝ) : z ⬝ᵥ (Bᵀ *ᵥ z)≤0 := by
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,energy_drift_matrix_action,
      physical_hartree_drift_dissipation hν hg hε hs]; exact neg_nonpos.mpr (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have bound := antitone_of_deriv_nonpos (fun s => (h s).differentiableAt) (fun s => by
    rw [(h s).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (non (f s))) ht
  simpa [f,oneCoefficientFlow] using bound

theorem physical_position_analysis (z : J → ℝ) :
    legMass (fun i => energyPositionRow U⁻¹ i ⬝ᵥ z)≤(1/ν^2)*legMass z := by
  have e (i : I) : energyPositionRow U⁻¹ i ⬝ᵥ z=(U⁻¹ *ᵥ (fun j => z (.inl j))) i := by
    simp [dotProduct,energyPositionRow,mulVec,Fintype.sum_sum_type]
  simp_rw [e]
  apply (physical_energy_inverse_root_bound hν hg hε hs _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold legMass; rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem physical_position_synthesis (z : I → ℝ) :
    legMass (∑ i,z i • energyPositionRow U⁻¹ i)≤(1/ν^2)*legMass z := by
  have eq : (∑ i,z i • energyPositionRow U⁻¹ i)=Sum.elim (U⁻¹ᵀ *ᵥ z) (fun _ : I => (0:ℝ)) := by
    funext j; cases j <;> simp [Finset.sum_apply,energyPositionRow,mulVec,dotProduct,mul_comm]
  rw [eq,(physical_energy_root_inverse hν hg hε hs).2.2]
  simpa [legMass,Fintype.sum_sum_type] using physical_energy_inverse_root_bound hν hg hε hs z

theorem physical_position_length (i : I) : legMass (energyPositionRow U⁻¹ i)≤1/ν^2 := by
  have e : (∑ j,((Pi.single i (1:ℝ) : I → ℝ) j) • energyPositionRow U⁻¹ j)=energyPositionRow U⁻¹ i := by
    simp [Pi.single_apply,ite_smul]
  have b := physical_position_synthesis hν hg hε hs (Pi.single i (1:ℝ))
  rw [e] at b; simpa [legMass,Pi.single_apply] using b

/-- Bessel bound for the entire family of propagated position readings.
Using duality against the sum with the measured coefficients avoids any dimension factor. -/
theorem physical_propagated_position_analysis (z : J → ℝ) {t : ℝ} (ht : 0≤t) :
    legMass (fun i => z ⬝ᵥ oneCoefficientFlow U t (energyPositionRow U⁻¹ i))≤(1/ν^2)*legMass z := by
  let S := oneCoefficientFlow U t
  let a := energyPositionRow U⁻¹
  let c := fun i => z ⬝ᵥ S (a i)
  let v := ∑ i,c i • a i
  have eq : z ⬝ᵥ S v=legMass c := by
    simp only [v,map_sum,map_smul,dotProduct_sum,dotProduct_smul,smul_eq_mul,legMass,c,pow_two]
  have b := (physical_one_coefficient_mass hν hg hε hs v ht).trans (physical_position_synthesis hν hg hε hs c)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (S v)
  change (z ⬝ᵥ S v)^2≤legMass z*legMass (S v) at cs
  rw [eq] at cs
  have k := cs.trans (mul_le_mul_of_nonneg_left b (leg_mass_nonneg z))
  change legMass c≤_
  rcases (leg_mass_nonneg c).eq_or_lt with hz|hz
  · rw [←hz]; exact mul_nonneg (by positivity) (leg_mass_nonneg _)
  · apply le_of_mul_le_mul_right (a:=legMass c) _ hz
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using k

end
end SlabHeat3D
