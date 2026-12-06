import SlabHeat3D.Proj194Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M L : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (L+1)
local notation "N" => normalizedGram U γ
local notation "H" => harmonicAction U

/-- Return the true Gram on the harmonic action to the differentiated
two-point expression. The differentiated multipoint and projection
terms still have to be evaluated in the third bullet of (194). -/
theorem return_bound194 (K : X) (hk : ∀ σ y,K (slotPerm σ y)=K y) (Y : X) :
    layerSize ((∑ h,slicedPair194 U γ h K)+((-3:ℂ)*ε) • allPairs U⁻¹ (H K)-
      Y-(ε:ℂ)^2 • massShift194 (star194 U ν ε) U K)≤
    layerSize ((∑ h,slicedPair194 U γ h K)-pairAction194 U γ (H K)-
      (ε:ℂ)^2 • massShift194 (star194 U ν ε) U K)+
    (∑ h,layerSize (multi194 p a s (L+1) true (driftLeg U h K)))+
    layerSize (Y-act194 N (H K)) := by
  have e : multi194 p a s (L+1) true (H K)=
      ∑ h,multi194 p a s (L+1) true (driftLeg U h K) := by
    simp only [action194]
    funext x
    simp only [sum_apply,act194,harmonicAction,mul_sum]
    exact sum_comm
  let f := ((L+1).factorial:ℂ)⁻¹
  have fp : ‖f‖≤1 := by
    unfold f
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  have u : layerSize (f • multi194 p a s (L+1) true (H K))≤
      ∑ h,layerSize (multi194 p a s (L+1) true (driftLeg U h K)) := by
    rw [smul_layer_size,e]
    exact (mul_le_of_le_one_left (layer_size_nonneg _) fp).trans (size_sum194 _ _)
  have tri (x y : X) : layerSize (x-y)≤layerSize x+layerSize y := by
    unfold layerSize
    rw [←add_div]
    exact div_le_div_of_nonneg_right (coeff_sub _ _) (Real.sqrt_nonneg _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl u) le_rfl)
  refine le_trans ?_ ((tri _ _).trans (add_le_add (tri _ _) le_rfl))
  apply le_of_eq
  congr 1
  rw [same_action194 p a s (harmonic_action_symmetric U hk)]
  unfold f allPairs
  abel

end
end SlabHeat3D.EulerSum
