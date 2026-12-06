import SlabHeat3D.OrthogonalGradientPower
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

def driftCost (ν g : ℝ) := 4*forwardCost ν g

include hg in
theorem drift_cost_one : 1≤driftCost ν g := by
  unfold driftCost
  linarith [forward_cost_one (ν:=ν) hg]

/-- Uniform norm of C, including both face frictions even when they overlap. -/
theorem energy_drift_bound :
    ArrayOperatorBound (energyDriftMatrix U) (driftCost ν g) := by
  intro x
  let a := fun i => x (Sum.inl i)
  let b := fun i => x (Sum.inr i)
  let c := forwardCost ν g
  have hc : 1≤c := forward_cost_one hg
  have drag (i : I) : (friction i*b i)^2≤4*b i^2 := by
    have h : (friction i)^2≤4 := by unfold friction; split_ifs <;> norm_num
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have e (i : I) : (-(U *ᵥ a) i-friction i*b i)^2≤2*((U *ᵥ a) i)^2+8*b i^2 := by
    nlinarith only [drag i,sq_nonneg ((U *ᵥ a) i-friction i*b i)]
  have h := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  change (∑ i,((energyDriftMatrix U *ᵥ x) i)^2)≤_
  rw [energy_drift_matrix_action,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i,((U *ᵥ b) i)^2)+(∑ i,(-(U *ᵥ a) i-friction i*b i)^2)≤
    (4*c)^2*((∑ i,a i^2)+∑ i,b i^2)
  have ca : 0≤c^2*(∑ i,a i^2) := by positivity
  have cb : (∑ i,b i^2)≤c^2*∑ i,b i^2 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)
  have ha : (∑ i,((U *ᵥ a) i)^2)≤c^2*∑ i,a i^2 := forward_root_bound hν hg he hs a
  have hb : (∑ i,((U *ᵥ b) i)^2)≤c^2*∑ i,b i^2 := forward_root_bound hν hg he hs b
  linarith only [h,ha,hb,ca,cb,show 0≤∑ i,b i^2 by positivity]

theorem array_sesquilinear_bound {Y : Type*} [Fintype Y] {A : Y → Y → ℝ} {c : ℝ}
    (hc : 0≤c) (ha : ArrayOperatorBound A c) (u v : Y → ℂ) :
    ‖∑ r,∑ i,(A r i:ℂ)*(conj (u i)*v r)‖≤
      c*(Real.sqrt (∑ i,‖u i‖^2)*Real.sqrt (∑ i,‖v i‖^2)) := by
  let w := fun r => ∑ i,(A r i:ℂ)*conj (u i)
  have h := array_bound_complex ha (fun i => conj (u i))
  simp only [RCLike.norm_conj] at h
  have e : Real.sqrt (∑ r,‖w r‖^2)≤c*Real.sqrt (∑ i,‖u i‖^2) := by
    simpa only [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc] using Real.sqrt_le_sqrt h
  simp_rw [←mul_assoc,←sum_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => ‖w r‖) (fun r => ‖v r‖)).trans
    (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _))

end
end SlabHeat3D
