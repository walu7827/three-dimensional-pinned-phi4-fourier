import SlabHeat3D.MixedSiteDrift
import SlabHeat3D.SameSiteReturn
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
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

theorem selected_read_length (K : X → ℂ) :
    cLength (selectedDrift U U⁻¹ K)/Real.sqrt V≤
      2*(j:ℝ)^2*P^2*pairAtZero U⁻¹ K := by
  have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
  have wp := pair_at_zero_nonneg U⁻¹ K
  have e (s : LegPair j) :
      cLength (twoLegAction U⁻¹ s (fun a => ∑ h ∈ s.val,driftLeg U h K a))≤
        P^2*(2*(pairAtZero U⁻¹ K*Real.sqrt V)) := by
    refine (two_leg_read_bound hν hg he hs s _).trans ?_
    rw [selected_site_identity hν hg he hs,show ∀ x y : ((Fin (j-2) → J) × I → ℂ),-x-y= -(x+y) by intros; abel]
    have a := (div_le_iff₀ vp).mp (same_site_le U⁻¹ K s true false)
    have b := (div_le_iff₀ vp).mp (same_site_le U⁻¹ K s false true)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show ∀ x : ((Fin (j-2) → J) × I → ℂ),cLength (-x)=cLength x from
      fun x => by simp [cLength,cMass]]
    exact (coeff_add _ _).trans ((add_le_add a b).trans_eq (by ring))
  have t := coeff_sum univ _ _ (fun s _ => e s)
  rw [card_univ] at t
  apply (div_le_iff₀ vp).mpr
  exact (t.trans (mul_le_mul_of_nonneg_right (pair_count j) (by positivity))).trans_eq (by ring)

def harmonicTensor (W : Matrix I I ℝ) (K : S) : S :=
  ⟨harmonicAction W K.val,harmonic_action_symmetric W K.property⟩

/-- The diagonal part of the comparison after (175), with the
paper's normalized same-site reading and the genuine projection Q. -/
theorem diagonal_read_bound {O : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {Q : S →ₗ[ℂ] S}
    {r : ℝ} (h : DiagonalGradeEstimate U ν g ε r O E Q) (K : S) :
    cLength ((Q K-harmonicTensor U K).val)/Real.sqrt V≤
      6*(j:ℝ)^2*P^2*(ε*pairAtZero U⁻¹ K.val)+
        r*(ε^2*(cLength K.val/Real.sqrt V)) := by
  have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
  have e : (Q K-harmonicTensor U K).val=
      ((Q K).val-diagonalApprox U U⁻¹ ε K.val)+(3*(ε:ℂ)) • selectedDrift U U⁻¹ K.val := by
    change (Q K).val-harmonicAction U K.val=_
    unfold diagonalApprox; abel
  rw [e]
  refine (div_le_div_of_nonneg_right ((coeff_add _ _).trans
    (add_le_add (h.second K) le_rfl)) vp.le).trans ?_
  rw [coeff_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,
    show ‖(3:ℂ)‖=(3:ℝ) by norm_num,add_div,mul_div_assoc,mul_div_assoc]
  have t := mul_le_mul_of_nonneg_left (selected_read_length hν hg he hs K.val)
    (by positivity : 0≤3*ε)
  linarith only [t]

end
end SlabHeat3D
