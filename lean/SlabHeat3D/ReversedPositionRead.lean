import SlabHeat3D.FrontPairRead
import SlabHeat3D.PositionReadBound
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

theorem reverse_position_read (A : Matrix I I ℝ) (s : LegPair (k+3)) (K : T₀) :
    cLength (sameSiteRead A s false false (reverseTensor K).val)=
      cLength (sameSiteRead A s false false K.val) := by
  have eq (t : Fin (k+1) → J) (i : I) :
      sameSiteRead A s false false (reverseTensor K).val (t,i)=
      (slotWeight momentumSign t:ℂ)*sameSiteRead A s false false K.val (t,i) := by
    rw [position_read_front,position_read_front,mul_sum]
    apply sum_congr rfl; intro y _
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    cases x <;> cases y <;>
      simp [reverseTensor,slot_weight_cons,energyPositionRow,momentumSign]
    ring
  unfold cLength cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [eq,norm_mul,momentum_sign_norm,one_mul]

omit [NeZero M] in
theorem reverse_sub (H K : symmetricTensors J k) :
    reverseTensor (H-K)=reverseTensor H-reverseTensor K := by
  apply Subtype.ext
  funext t
  simp [reverseTensor,mul_sub]

theorem weighted_return_sub (A : Matrix I I ℝ) (H K : T₀) :
    weightedReturn A (H-K)=weightedReturn A H-weightedReturn A K := by
  let D := weightedReturn A (H-K)-(weightedReturn A H-weightedReturn A K)
  have z : ((k+1).factorial:ℂ)*(∑ t,conj (D.val t)*D.val t)=0 := by
    have t := factorial_return_pair A D (H-K)
    simp only [Submodule.coe_sub,Pi.sub_apply,mul_sub,sum_sub_distrib,
      factorial_return_pair A D] at t
    change ((k+1).factorial:ℂ)*(∑ t,conj (D.val t)*
      ((weightedReturn A (H-K)).val t-((weightedReturn A H).val t-(weightedReturn A K).val t)))=0
    simp only [mul_sub,sum_sub_distrib,←t,sub_self]
  rw [tensor_self_pair,mul_eq_zero] at z
  have a := z.resolve_left (by exact_mod_cast Nat.factorial_ne_zero (k+1))
  rw [Complex.ofReal_eq_zero] at a
  exact sub_eq_zero.mp (show D=0 from Subtype.ext (coeff_zero (x:=D.val)
    (by rw [cLength,a,Real.sqrt_zero])))

end
end SlabHeat3D
