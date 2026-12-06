import SlabHeat3D.Slice194CrossPhysical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
local notation "F" => driftCost ν 1
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "B₀" => energyDriftMatrix U
local notation "M₀" => massShift194 (star194 U ν ε) U
local notation "j₀" => ((l+1:ℕ):ℝ)

theorem mass_sym194 {K : X} (hk : ∀ σ t,K (slotPerm σ t)=K t)
    (σ : Equiv.Perm (Fin (l+1))) (t : Fin (l+1) → J) :
    M₀ K (slotPerm σ t)=M₀ K t := by
  let B := star194 U ν ε*(B₀)ᵀ
  have e (h) : leg194 B h K (slotPerm σ t)=leg194 B (σ h) K t := by
    apply sum_congr rfl; intro r _
    have eq : Function.update (slotPerm σ t) h r=slotPerm σ (Function.update t (σ h) r) := by
      funext j
      change Function.update (slotPerm σ t) h r j=Function.update t (σ h) r (σ j)
      by_cases hj : j=h
      · subst j; simp
      rw [Function.update_of_ne hj,Function.update_of_ne (σ.injective.ne hj)]
      rfl
    rw [eq,hk]; rfl
  simp only [massShift194,Pi.neg_apply,sum_apply]
  congr 1
  change (∑ h,leg194 B h K (slotPerm σ t))=∑ h,leg194 B h K t
  simp_rw [e]
  exact Equiv.sum_comp σ (fun h => leg194 B h K t)

theorem mass_size194 {K : X} (hk : ∀ σ t,K (slotPerm σ t)=K t) :
    layerSize (M₀ K)≤j₀*forceGapCost ν*F*layerSize K := by
  have ep := star_norm194 (n:=n) (M:=M) p a s
  have gp := (norm_nonneg _).trans ep
  rw [layerSize,layerSize,←mul_div_assoc,massShift194,coeff_length,WithLp.toLp_neg,norm_neg,
    ←coeff_length]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have each (h) : cLength (leg194 (star194 U ν ε*(B₀)ᵀ) h K)≤forceGapCost ν*(F*cLength K) := by
    rw [←compose194]
    exact (coeff_of_square (x:=leg194 (star194 U ν ε) h (driftLeg U h K))
      (y:=driftLeg U h K) (norm_nonneg _) (leg_mass194 _ _ _)).trans
      (mul_le_mul ep (drift_leg_length p zero_le_one a s h hk) (coeff_nonneg _) gp)
  rw [show (∑ h,leg194 (star194 U ν ε*(B₀)ᵀ) h K)=
    fun x => ∑ h,leg194 (star194 U ν ε*(B₀)ᵀ) h K x by funext x; rw [sum_apply]]
  refine (coeff_sum univ _ _ (fun h _ => each h)).trans_eq ?_
  rw [card_univ,Fintype.card_fin]
  ring

end
end SlabHeat3D.EulerSum
