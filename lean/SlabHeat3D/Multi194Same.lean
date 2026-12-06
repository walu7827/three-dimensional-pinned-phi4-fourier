import SlabHeat3D.Multi194Action
import SlabHeat3D.Multi194Harmonic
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
local notation "v₀" => hartreeProfile n M p zero_le_one a s
variable {h R : ℝ}

variable {k : ℕ}
local notation "Y" => ComplexSlots J k
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "γ" => gibbs n M ν 1 ε
local notation "ρ" => referenceGibbs U
local notation "P" => tensorEntry (chartEntry U)

theorem same_chart194 (x y : Fin k → J) :
    arraySandwich P P (fun u v => ∑ q ∈ others194 k k,matrix194 p a s q true u v) x y=
      otherGram194 U γ x y-ε*arraySandwich P P (harmonicFirstEntry v₀ ρ) x y := by
  have e (u v : Fin k → J) :
      (∑ q ∈ others194 k k,matrix194 p a s q true u v)=
        (∑ q ∈ others194 k k,rawPart194 p a s q (Sum.elim u v) 1)-
          ε*harmonicFirstEntry v₀ ρ u v := by
    simp only [matrix194,residual194,if_true,sum_sub_distrib,slopes194 p a s]
    rw [sum_eq_zero (f:=fun q => rawPart194 p a s q (Sum.elim u v) 0)
      (fun q h => nonpair_zero194 p a s q h _),sub_zero]
  simp only [e,array_sandwich_sub,array_sandwich_scale,other_change194 p a s]

/-- The actual pure Appell Gram, prior to orthogonal projection.
The harmonic first variation has exactly the coefficient -3ε. -/
theorem same_action194 {K : Y} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    act194 (normalizedGram U γ) K=
      pairAction194 U γ K+((-3:ℂ)*ε) • (fun x => ∑ t : LegPair k,twoLegAction U⁻¹ t K x)+
        (k.factorial:ℂ)⁻¹ • multi194 p a s k true K := by
  rw [action194]
  funext x
  have t := two_leg_complex_slope p zero_le_one a s K hk x
  rw [show ((ε*(-3):ℝ):ℂ)=(-3:ℂ)*ε by push_cast; ring] at t
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←t,act194,pairAction194,mul_sum,
    ←sum_add_distrib]
  apply sum_congr rfl; intro y _
  rw [same_chart194,normalizedGram,energy_split194,diagonal_gram_scale]
  change _=_+((ε*(arraySandwich P P (harmonicFirstEntry v₀ ρ) x y/gramScale k k):ℝ):ℂ)*K y+_
  rw [diagonal_gram_scale]
  push_cast
  ring

end
end SlabHeat3D.EulerSum
