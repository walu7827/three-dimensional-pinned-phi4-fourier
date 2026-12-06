import SlabHeat3D.EnergyAppellGradient
import SlabHeat3D.LowerSlicePower
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth

private def block (B : Matrix I I ℝ) (m : Measure Ph) (K : (Fin k → J) → ℂ) (x : Ph) :=
  (Real.sqrt (k.factorial:ℝ):ℂ)⁻¹*energyAppellTensor B m K x

private theorem split_lower (B : Matrix I I ℝ) (m : Measure Ph) (z : T → ℂ) :
    lowerEvaluation B m z = fun x =>
      ∑ r : Fin (L+1),block B m (fun t => z ⟨r,t⟩) x := by
  funext x
  rw [lowerEvaluation,Fintype.sum_sigma]
  simp only [normalizedAppell,block,energyAppellTensor,Complex.ofReal_mul,Complex.ofReal_inv,mul_sum,div_eq_mul_inv]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro a _
  ring

private theorem zero_block (B A : Matrix I I ℝ) (m : Measure Ph)
    (K : (Fin 0 → J) → ℂ) (i : J) (x : Ph) :
    energyPartial A i (block B m K) x=0 := by
  have e : block B m K=fun _ => block B m K 0 := by
    funext y
    simp [block,energyAppellTensor,energyAppell,appellCoefficient,subsetProduct,labelProduct]
  rw [e]
  simp [energyPartial]

private theorem factor (r : ℕ) :
    (Real.sqrt ((r+1).factorial:ℝ):ℂ)⁻¹*((r+1:ℕ):ℂ)=
      (Real.sqrt (r.factorial:ℝ):ℂ)⁻¹*(Real.sqrt ((r+1:ℕ):ℝ):ℂ) := by
  have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (r+1))
  have p : (Real.sqrt ((r+1:ℕ):ℝ):ℂ)≠0 := by
    exact_mod_cast (by positivity : 0<Real.sqrt ((r+1:ℕ):ℝ)).ne'
  have q : (Real.sqrt ((r+1:ℕ):ℝ):ℂ)^2=((r+1:ℕ):ℂ) := by exact_mod_cast e
  rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul,←q,mul_inv]
  field_simp

private theorem block_gradient (m : Measure Ph) [IsProbabilityMeasure m]
    (K : (Fin (k+1) → J) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (i : J) (x : Ph) :
    energyPartial U⁻¹ i (block U m K) x =
      block U m (fun t => (Real.sqrt ((k+1:ℕ):ℝ):ℂ)*K (slotCons i t)) x := by
  have d := ((energy_tensor_growth U m K).1.differentiable (by simp) x).hasFDerivAt
  have e : energyPartial U⁻¹ i (block U m K) x =
      (Real.sqrt ((k+1).factorial:ℝ):ℂ)⁻¹*energyPartial U⁻¹ i (energyAppellTensor U m K) x := by
    unfold energyPartial block
    rw [(d.const_mul _).fderiv]
    rfl
  rw [e,energy_tensor_gradient hν hg he hs m K hk,←mul_assoc,factor]
  simp only [block,energyAppellTensor,mul_sum]
  apply sum_congr rfl; intro t _
  ring

private theorem sum_gradient (m : Measure Ph) (z : T → ℂ) (i : J) (x : Ph) :
    energyPartial U⁻¹ i (lowerEvaluation U m z) x =
      ∑ r : Fin (L+1),energyPartial U⁻¹ i (block U m (fun t => z ⟨r,t⟩)) x := by
  have h (r : Fin (L+1)) : TG (block U m (fun t => z ⟨r,t⟩)) :=
    (Function.HasTemperateGrowth.const _).mul (energy_tensor_growth _ _ _)
  rw [split_lower]
  unfold energyPartial
  rw [fderiv_fun_sum (fun r _ => (h r).1.differentiable (by simp) x),ContinuousLinearMap.sum_apply]

theorem constant_lower_gradient (m : Measure Ph) (z : DegreeIndex J 0 → ℂ) (i : J) (x : Ph) :
    energyPartial U⁻¹ i (lowerEvaluation U m z) x=0 := by
  rw [sum_gradient hν hg he hs,Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty,sum_empty,add_zero]
  exact zero_block _ _ _ (fun t => z ⟨0,t⟩) _ _

theorem lower_appell_gradient (m : Measure Ph) [IsProbabilityMeasure m]
    (z : symmetricDegrees J (L+1)) (i : J) :
    energyPartial U⁻¹ i (lowerEvaluation U m z.val) =
      lowerEvaluation U m (lowerSlice z i).val := by
  funext x
  rw [sum_gradient hν hg he hs,Fin.sum_univ_succ,split_lower]
  have e := zero_block U U⁻¹ m (fun t => z.val ⟨0,t⟩) i x
  refine (congrArg₂ (· + ·) e rfl).trans ((zero_add _).trans ?_)
  apply sum_congr rfl; intro r _
  exact block_gradient hν hg he hs m (k:=r.val) (fun t => z.val ⟨r.succ,t⟩) (z.property r.succ) i x

end
end SlabHeat3D
