import SlabHeat3D.Cross198Uniform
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
local notation "H₄" => ComplexSlots J 4

open Fin.CommRing
/-- Dominate both terms of the coefficient difference by the same
labelled envelope from (191), uniformly in frequency. -/
theorem frequency_cost198 (hn : 0<n) (B ξ : ℝ) (x : ComplexSlots J 2)
    {b : ℝ} (h : ∀ t,layerSize (u191 (hartreeEnergyRoot n M p zero_le_one he hs) B ξ x 1 t)≤b) :
    let A := hartreeEnergyRoot n M p zero_le_one he hs
    let R := growingWindows B n
    let w := paperWeights R (fun _ => 1) ξ
    let K := nextLayerX A R w x 1
    let H := action197 A 0 false (layerY A R w x 1)
    layerSize ((-120*(ε:ℂ)) • return197 A false (Equiv.refl _) K-(6*(ε:ℂ)) • H)≤
      126*(readingScale ν*(1+1/ν)^3)*(ε*Real.sqrt n)*((Fintype.card (Path191 2):ℝ)*b) := by
  intro A R w K H
  let L := readingScale ν*(1+1/ν)^3
  have lp : 0≤L := mul_nonneg (reading_scale_pos ν).le (by positivity)
  let f := fun t => return197 A false (Equiv.refl _) (u191 A B ξ x 1 t)
  have t : layerSize (∑ i,f i)≤(Fintype.card (Path191 2):ℝ)*(L*b) := by
    refine (sum_size198 f).trans ?_
    have a (i) : layerSize (f i)≤L*b :=
      (uniform_return198 p he hs _).trans (mul_le_mul_of_nonneg_left (h i) lp)
    simpa using sum_le_sum (s:=univ) (fun i _ => a i)
  have eq : (6*(ε:ℂ)) • H=(-6*(ε:ℂ)*(Real.sqrt n:ℂ)) • ∑ i,f i := by
    have e : (∑ i,f i)=-((Real.sqrt n:ℂ)⁻¹ • H) := return_birth198 A B ξ x
    have nz : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
    rw [e,smul_neg,smul_smul,mul_assoc (-6*(ε:ℂ)),mul_inv_cancel₀ nz,mul_one,
      neg_mul,neg_smul,neg_neg]
  have sub (a b : H₄) : layerSize (a-b)≤layerSize a+layerSize b := by
    unfold layerSize
    rw [←add_div]
    exact div_le_div_of_nonneg_right (coeff_sub _ _) (Real.sqrt_nonneg _)
  have k := (uniform_return198 p he hs K).trans
    (mul_le_mul_of_nonneg_left (birth_size198 A B ξ x hn h) lp)
  rw [eq]
  refine (sub _ _).trans ?_
  rw [smul_layer_size,smul_layer_size]
  refine (add_le_add (mul_le_mul_of_nonneg_left k (norm_nonneg _))
    (mul_le_mul_of_nonneg_left t (norm_nonneg _))).trans_eq ?_
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_ofNat,L]
  ring

end
end SlabHeat3D.EulerSum
