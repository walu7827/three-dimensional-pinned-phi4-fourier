import SlabHeat3D.Multi194Same
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {h R : ℝ}

variable {k : ℕ}
local notation "Y" => ComplexSlots J k
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "γ" => gibbs n M ν 1 ε

theorem pure_bound194 {K : Y} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    layerSize (act194 (normalizedGram U γ) K-K-
      ((-3:ℂ)*ε) • (fun x => ∑ t : LegPair k,twoLegAction U⁻¹ t K x)-
      (ε:ℂ)^2 • (∑ h,leg194 (star194 U ν ε) h K))≤
    layerSize (pairAction194 U γ K-K-(ε:ℂ)^2 • (∑ h,leg194 (star194 U ν ε) h K))+
      layerSize (multi194 p a s k true K) := by
  have add (X₁ X₂ : Y) : layerSize (X₁+X₂)≤layerSize X₁+layerSize X₂ := by
    unfold layerSize
    rw [←add_div]
    exact div_le_div_of_nonneg_right (coeff_add _ _) (Real.sqrt_nonneg _)
  have fac : ‖(k.factorial:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
  have small (X₁ : Y) : layerSize ((k.factorial:ℂ)⁻¹ • X₁)≤layerSize X₁ := by
    rw [smul_layer_size]
    exact mul_le_of_le_one_left (layer_size_nonneg _) fac
  rw [same_action194 p a s hk]
  refine le_trans ?_ (add_le_add le_rfl (small (multi194 p a s k true K)))
  refine le_trans ?_ (add _ _)
  apply le_of_eq
  congr 1
  abel

end
end SlabHeat3D.EulerSum
