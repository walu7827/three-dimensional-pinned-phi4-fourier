import SlabHeat3D.Crossing231Local
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "Y" => hartreeState U U⁻¹

private theorem q_restrict231 (V : Mat) (x : J → ℂ) :
    cLength (qRow229 V *ᵥ x)≤cLength (complexChart V *ᵥ x) := by
  change cLength (fun i : I => (complexChart V *ᵥ x) (.inl i))≤_
  exact restrict231 Sum.inl Sum.inl_injective (complexChart V *ᵥ x)

theorem pos_length231 (x : J → ℂ) :
    cLength (qRow229 U⁻¹ *ᵥ x)≤(1+1/ν)*cLength x := by
  have a : cLength (complexChart U⁻¹ *ᵥ x)≤(1+1/ν)*cLength x :=
    coeff_of_square (by positivity) (array_bound_complex (inverse_chart_bound hν zero_le_one he hs) x)
  exact (q_restrict231 U⁻¹ x).trans a

theorem pin_length231 (x : J → ℂ) :
    cLength (qRow229 U *ᵥ x)≤forwardCost ν 1*cLength x :=
  (q_restrict231 U x).trans (hartree_chart_action hν he hs x)

theorem mom_length231 (x : J → ℂ) :
    cLength (pRow229 n M *ᵥ x)≤cLength x := by
  rw [p_row229]
  exact restrict231 Sum.inr Sum.inr_injective _

def storeCost231 (ν : ℝ) := 1/2+ (1/2*(1+1/ν)*forwardCost ν 1+2*(1+1/ν)^2)

theorem store_bound231 (hn : 0<n) (x y : J → ℂ) :
    ‖storeForm229 U x y‖≤storeCost231 ν*cLength x*cLength y := by
  have hj : (1:ℝ)≤n := by exact_mod_cast hn
  have p := coeff_nonneg x
  have q := coeff_nonneg y
  unfold storeForm229
  refine (norm_add_le _ _).trans ((add_le_add (layer_bound231 _ _)
    ((norm_sub_le _ _).trans (add_le_add (layer_bound231 _ _) le_rfl))).trans ?_)
  rw [norm_div,Complex.norm_natCast]
  refine (add_le_add ?_ (add_le_add ?_ ?_)).trans_eq (b:=1/2*cLength x*cLength y+
    (1/2*((1+1/ν)*cLength x)*(forwardCost ν 1*cLength y)+
    2*((1+1/ν)*cLength x)*((1+1/ν)*cLength y))) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (mom_length231 x) (by norm_num))
      (mom_length231 y) (coeff_nonneg _) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pos_length231 hν he hs x) (by norm_num))
      (pin_length231 hν he hs y) (coeff_nonneg _) (by positivity)
  · refine (div_le_self (norm_nonneg _) hj).trans ((bond_bound231 _ _).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pos_length231 hν he hs x) (by norm_num))
      (pos_length231 hν he hs y) (coeff_nonneg _) (by positivity)
  · unfold storeCost231
    ring

theorem storage_uniform231 (hn : 0<n) :
    PairBound (storageMat229 (M:=M) U) (storeCost231 ν) := by
  intro x y
  rw [store_pair229,norm_div,Complex.norm_ofNat]
  have a := (norm_add_le _ _).trans (add_le_add
    (store_bound231 hν he hs hn x y) (store_bound231 hν he hs hn y x))
  linarith only [a]

theorem current_uniform231 : PairBound (currentMat229 (n:=n) (M:=M) U) (4*(1+1/ν)) := by
  have e (x y : J → ℂ) : ‖fluxForm229 U x y‖≤2*cLength x*((1+1/ν)*cLength y) := by
    have := coeff_nonneg x
    exact (bond_bound231 _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (mom_length231 x) (by norm_num))
      (pos_length231 hν he hs y) (coeff_nonneg _) (by positivity))
  intro x y
  rw [flux_pair229]
  exact ((norm_add_le _ _).trans (add_le_add (e x y) (e y x))).trans_eq (by ring)

end
end SlabHeat3D
