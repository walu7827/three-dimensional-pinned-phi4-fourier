import SlabHeat3D.TrueGradeReturn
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

theorem position_read_bound (s : LegPair k) (K : (Fin k → J) → ℂ) :
    cLength (sameSiteRead U⁻¹ s false false K)≤P₀^2*cLength K := by
  unfold cLength
  rw [←Real.sqrt_sq (show 0≤P₀^2 by positivity),←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [Fintype.sum_prod_type,sum_fill_legs s (fun t => ‖K t‖^2),sum_comm
    (s:=univ (α:=Fin 2 → J)),mul_sum]
  apply sum_le_sum; intro t _
  have e (i : I) : sameSiteRead U⁻¹ s false false K (t,i)=
      ∑ b,(tensorEntry (chartEntry U⁻¹) (doubleSite n M i) b:ℂ)*K (fillLegs s b t) := by
    simp only [sameSiteRead,siteReadingRow,Bool.false_eq_true,if_false,tensorEntry,
      Fin.prod_univ_two,doubleSite,Function.Embedding.coeFn_mk,Complex.ofReal_mul]
  simp_rw [e]
  exact gram_restrict_bound _
    (tensor_array_bound _ (inverse_chart_bound (n:=n) (M:=M) hν hg he hs) 2)
    (doubleSite n M) (Function.Embedding.refl _) (fun b => K (fillLegs s b t))

theorem read_difference (A : Matrix I I ℝ) (s : LegPair k) (a b : (Fin k → J) → ℂ) :
    sameSiteRead A s false false (a-b)=sameSiteRead A s false false a-sameSiteRead A s false false b := by
  funext t
  simp only [sameSiteRead,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [NeZero M] in
theorem momentum_sign_norm (t : Fin k → J) : ‖(slotWeight momentumSign t:ℂ)‖=1 := by
  have e (u : J) : ‖momentumSign u‖=1 := by cases u <;> simp [momentumSign]
  rw [Complex.norm_real,slotWeight,norm_prod]
  simp [e]

theorem reverse_length (K : symmetricTensors J k) :
    cLength (reverseTensor K).val=cLength K.val := by
  simp only [cLength,cMass,reverseTensor,norm_mul,momentum_sign_norm,one_mul]

end
end SlabHeat3D
