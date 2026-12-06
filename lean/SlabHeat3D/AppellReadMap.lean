import SlabHeat3D.SignedTailLimit
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "γ" => gibbs n M ν g ε
variable {T : ℝ}

def complexRaiseMap (A : Mat) : ComplexSlots J (k+1) →ₗ[ℂ] ComplexSlots J (k+3) where
  toFun := complexRaise A
  map_add' := by
    intro x y
    funext v
    simp only [raise_average,symSlots,rawRise,Pi.smul_apply,smul_eq_mul,sum_apply,
      Function.comp_apply,attachThree,attachLeg,complexMomentumSlice,Pi.add_apply,mul_add,
      sum_add_distrib]
  map_smul' := by
    intro c x
    funext v
    simp only [RingHom.id_apply,raise_average,symSlots,rawRise,Pi.smul_apply,smul_eq_mul,
      sum_apply,Function.comp_apply,attachThree,attachLeg,complexMomentumSlice,
      mul_left_comm _ c,←mul_sum]

/-- At fixed frequency the full source acts linearly on the Appell
coefficients. Keep the time horizon and the slab volume in this map. -/
def appellReadMap (B : Mat) (T ξ : ℝ) : ComplexSlots J k →ₗ[ℂ] ℂ where
  toFun x := (slabVolume n M:ℂ)⁻¹*∑ v,
    (∫ t in Ioc 0 T,portPhase ξ t*truePair ν g ε (fun y => (energyAppell B γ v y:ℂ)) t)*x v
  map_add' := by intro x y; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,←mul_sum]

include hν hg he hn in
theorem appell_read_map_eq (ht : 0≤T) (B : Mat) (ξ : ℝ) (x : ComplexSlots J k) :
    sourceRead ν g ε T ξ (energyAppellTensor B γ x)=appellReadMap (ν:=ν) (g:=g) (ε:=ε) B T ξ x := by
  rw [source_read_time hν hg he hn _ ht (temperate_complex_mem hν hg he
    (energy_tensor_growth _ _ _)),intervalIntegral.integral_of_le ht,div_eq_inv_mul]
  change _=(slabVolume n M:ℂ)⁻¹*∑ v,
    (∫ t in Ioc 0 T,portPhase ξ t*truePair ν g ε (fun y => (energyAppell B γ v y:ℂ)) t)*x v
  congr 1
  simp only [appell_pair_coordinates hν hg he hn,mul_sum,←mul_assoc,←integral_mul_const]
  apply integral_finset_sum
  intro v _
  have c := (reversed_trace hν hg he hn
    (temperate_complex_mem hν hg he (Complex.ofRealCLM.hasTemperateGrowth.comp
      (energy_appell_growth B γ v))) 0).1
  exact (((phase_cont ξ).mul c).intervalIntegrable (μ:=volume) 0 T).1.mul_const _

end
end SlabHeat3D
