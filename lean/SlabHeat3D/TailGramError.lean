import SlabHeat3D.GeneratorSlices
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "d" => (L+1+1:ℕ)
local notation "Y" => Fin d → J
local notation "G" => gradeGradientCost ν g (L+1)


/-- Use (174) at the degree left after differentiating. Contraction
with C does not cost a dimension factor. -/
theorem slice_gram_error {b : ℕ} (hb : d≤b)
    (small : ε*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)≤1/10)
    (H K : Y → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    {p q : J → Ph → ℂ}
    (hp : ∀ i,IsGibbsGrade U γ (headSlices H i) (p i))
    (hq : ∀ i,IsGibbsGrade U γ (headSlices K i) (q i)) :
    ‖(d:ℂ)^2*slicePair U γ p q-(Nat.factorial d:ℂ)*slicedDrift U U⁻¹ ε H K‖≤
      (Nat.factorial d:ℝ)*(d:ℝ)*(F*(ε^2*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)))*
        (cLength H*cLength K) := by
  obtain ⟨A,_,pair,err⟩ := orthogonal_two_leg_expansion (n:=n) (M:=M) hν hg he hs
    ((Nat.le_succ (L+1)).trans hb) le_rfl small
  let w := fun i => A (headSlices K i)
  have e : slicePair U γ p q=((L+1).factorial:ℂ)*tailForm B (headSlices H) w := by
    unfold slicePair tailForm
    rw [mul_sum]
    apply sum_congr rfl; intro r _
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [(pair _ _ _ _ (hp i) (hq r)).2,mul_left_comm]
  have le := tail_form_error (zero_le_one.trans (drift_cost_one (ν:=ν) hg))
    (energy_drift_bound hν hg he hs)
    (show 0≤ε^2*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4) by positivity)
    H K w (tailApprox U⁻¹ ε K) (by
      intro i
      have h := err (headSlices K i) (complex_slice_symmetry hk i)
      refine le_trans (le_of_eq (sum_congr rfl (fun t _ => ?_))) h
      dsimp only [tailApprox,w]
      rw [show ∀ x y z : ℂ,x-(y-z)=x-y+z by intros; ring])
  have id : (d:ℂ)^2*slicePair U γ p q-(Nat.factorial d:ℂ)*slicedDrift U U⁻¹ ε H K =
      (Nat.factorial d:ℂ)*(d:ℂ)*(tailForm B (headSlices H) w-
        tailForm B (headSlices H) (tailApprox U⁻¹ ε K)) := by
    rw [e,slicedDrift,Nat.factorial_succ (L+1),Nat.cast_mul]
    ring
  rw [id,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0≤(Nat.factorial d:ℝ)*(d:ℝ))).trans_eq (by ring)

end
end SlabHeat3D
