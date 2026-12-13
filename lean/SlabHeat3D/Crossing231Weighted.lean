import SlabHeat3D.Crossing231Energy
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

open scoped ComplexConjugate

theorem weighted_error231 (X : ℝ) (x : J → ℂ) (hx : cMass x=1) :
    ‖storeForm229 U x (fun i => conj (x i))-((1/2-X:ℝ):ℂ)‖≤
      cLength (osc231 X (pRow229 n M *ᵥ x))+
      cLength (osc231 X (qRow229 U⁻¹ *ᵥ x))*forwardCost ν 1+2*(1+1/ν)^2/n := by
  let y := fun i => conj (x i)
  have i := physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one he hs
  have z := energy_unit231 U i.1 i.2.2 x hx
  have a : cLength x=1 := by rw [cLength,hx,Real.sqrt_one]
  have b : cLength y=1 := by simpa only [cLength,cMass,y,Complex.norm_conj] using a
  have t : storeForm229 U x y-((1/2-X:ℝ):ℂ)=
      osc231 X (pRow229 n M *ᵥ x) ⬝ᵥ (pRow229 n M *ᵥ y)+
      osc231 X (qRow229 U⁻¹ *ᵥ x) ⬝ᵥ (qRow229 U *ᵥ y)-
      bond229 (qRow229 U⁻¹ *ᵥ x) (qRow229 U⁻¹ *ᵥ y)/n := by
    rw [storeForm229,layer_error231 X,layer_error231 X]
    dsimp only [y]
    linear_combination ((1/2-X:ℝ):ℂ)*z
  rw [t]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have e := (dot231 (osc231 X (pRow229 n M *ᵥ x)) _).trans
      (mul_le_mul_of_nonneg_left (mom_length231 y) (coeff_nonneg _))
    simpa only [b,mul_one] using e
  · have e := (dot231 (osc231 X (qRow229 U⁻¹ *ᵥ x)) _).trans
      (mul_le_mul_of_nonneg_left (pin_length231 hν he hs y) (coeff_nonneg _))
    simpa only [b,mul_one] using e
  · rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e := (bond_bound231 _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pos_length231 hν he hs x) (by norm_num))
      (pos_length231 hν he hs y) (coeff_nonneg _) (by rw [a]; positivity))
    simpa only [a,b,mul_one,pow_two,mul_assoc] using e

end
end SlabHeat3D
