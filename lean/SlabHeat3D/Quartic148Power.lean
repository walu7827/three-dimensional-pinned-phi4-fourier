import SlabHeat3D.ReturnFrame
import SlabHeat3D.ComplexAppellPair
import SlabHeat3D.GibbsGradePower
import SlabHeat3D.QuadraticLayerInput
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M

def slotGram148 (ν : ℝ) (k : ℕ) :=
  Real.exp (chartExponent ν 1 (rawGramExponent ν 1)*((k:ℝ)+1)^2)

/-- Restrict the uniform cumulant matrix to the ordered labels of (148).
This keeps the factorial normalization and needs no symmetry of K. -/
theorem slotPower148 {k : ℕ} (K : ComplexSlots J k) :
    testPower ν 1 ε (energyAppellTensor W G K)≤
      (slotGram148 ν k)*((k.factorial:ℝ)*layerSize K^2) := by
  let p := topColumns J k
  let y := factorialInput K
  let w := fun a => ∑ d,(degreeGram W G (p a) (p d):ℂ)*y d
  have g := degree_gram_bound (n:=n) (M:=M) (L:=k) hν unitSpring he hs
    (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  rw [static_law_actual] at g
  have b : cLength w≤(slotGram148 ν k)*cLength y :=
    coeff_of_square (Real.exp_pos _).le (gram_restrict_bound _ g p p y)
  have u := appell_combination_pair hν unitSpring he hs p p y y
  obtain ⟨_,e⟩ := complex_square_real u.1
  have v := (return_dot_norm (fun a => conj (y a)) w).trans
    (mul_le_mul_of_nonneg_left b (coeff_nonneg _))
  rw [show cLength (fun a => conj (y a))=cLength y by simp [cLength,cMass],
    mul_left_comm,←sq,c_length_sq] at v
  unfold w at v
  rw [←u.2,e,Complex.norm_real,Real.norm_eq_abs] at v
  have r := (le_abs_self _).trans v
  unfold p y at r
  rw [factorial_input_evaluation,cMass,factorial_input_power] at r
  have vp : 0<V := slab_volume_pos
  unfold testPower
  apply (div_le_div_of_nonneg_right r vp.le).trans_eq
  rw [layerSize,div_pow,c_length_sq,Real.sq_sqrt vp.le]
  unfold cMass
  ring

end
end SlabHeat3D.EulerSum
