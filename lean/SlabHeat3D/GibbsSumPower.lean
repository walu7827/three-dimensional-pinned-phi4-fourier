import SlabHeat3D.ReturnExpansion
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "P₀" => (1+1/ν)
local notation "S₀" => symmetricTensors J (k+1)
local notation "T₀" => symmetricTensors J (k+3)

include hν hg he in
theorem gibbs_sum_power {f a : Ph → ℂ} (hf : TG f) (ha : TG a) {R : ℝ}
    (p : Real.sqrt (testPower ν g ε f)≤R) (q : Real.sqrt (testPower ν g ε a)≤R) :
    Integrable (fun x => ‖(f+a) x‖^2) γ ∧ Real.sqrt (testPower ν g ε (f+a))≤2*R := by
  have i {b : Ph → ℂ} (h : TG b) :=
    (complex_square_real (tempered_pair_integrable hν hg he h h)).1
  have ia := i ha
  have ib := i hf
  have ic := i (hf.add ha)
  have e : (∫ x,‖(f+a) x‖^2 ∂γ)≤∫ x,2*‖f x‖^2+2*‖a x‖^2 ∂γ := by
    apply integral_mono ic ((ib.const_mul _).add (ia.const_mul _))
    intro x
    have w := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (a x)) 2
    change ‖f x+a x‖^2≤2*‖f x‖^2+2*‖a x‖^2
    nlinarith only [w,sq_nonneg (‖f x‖-‖a x‖)]
  rw [integral_add (ib.const_mul _) (ia.const_mul _),integral_const_mul,integral_const_mul] at e
  have hp := (Real.sqrt_le_iff.mp p).2
  have hq := (Real.sqrt_le_iff.mp q).2
  have b := div_le_div_of_nonneg_right e (slab_volume_pos (n:=n) (M:=M)).le
  rw [add_div,mul_div_assoc,mul_div_assoc] at b
  refine ⟨ic,Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_le_iff.mp p).1,?_⟩⟩
  unfold testPower at *
  linarith only [hp,hq,b]

end
end SlabHeat3D
