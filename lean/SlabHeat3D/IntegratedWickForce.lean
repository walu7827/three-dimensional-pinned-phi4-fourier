import SlabHeat3D.HarmonicSixthProjection
import SlabHeat3D.FullTripleIntegral
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
open scoped ComplexConjugate
local notation "cH" => hartreeProfile n M hν hg he hs
variable {R : ℝ} {w : ℝ → ℂ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem perturbation_add {f p : Ph → ℂ} (hf : Function.HasTemperateGrowth f)
    (hp : Function.HasTemperateGrowth p) (c : Field n M) :
    hartreePerturbation c (f+p)=hartreePerturbation c f+hartreePerturbation c p := by
  have a := hartree_perturbation_sub c (hf.add hp) hp
  rw [add_sub_cancel_right] at a
  exact sub_eq_iff_eq_add.mp a.symm

theorem perturbation_smul {f : Ph → ℂ} (hf : Function.HasTemperateGrowth f)
    (c : Field n M) (z : ℂ) : hartreePerturbation c (z • f)=z • hartreePerturbation c f := by
  funext x
  rw [hartreePerturbation,((hf.1.differentiable (by simp) x).hasFDerivAt.const_smul z).fderiv]
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,hartreePerturbation,
    mul_left_comm _ z,mul_sum]

/-- At a fixed phase point, applying the physical B to a Wick polynomial
is continuous and linear in its finite coefficient array. -/
def wickForceAt (V : Mat) (c : Field n M) (x : Ph) : ComplexSlots J k →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun K => hartreePerturbation c (energyAppellTensor V (referenceGibbs V) K) x
    map_add' := by
      intro K L
      have e : energyAppellTensor V (referenceGibbs V) (K+L)=
          energyAppellTensor V (referenceGibbs V) K+energyAppellTensor V (referenceGibbs V) L := by
        funext y
        simp only [energyAppellTensor,Pi.add_apply,mul_add,sum_add_distrib]
      rw [e,perturbation_add (energy_tensor_growth _ _ _) (energy_tensor_growth _ _ _)]
      rfl
    map_smul' := by
      intro z K
      have e : energyAppellTensor V (referenceGibbs V) (z • K)=
          z • energyAppellTensor V (referenceGibbs V) K := by
        funext y
        simp only [energyAppellTensor,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm _ z]
      rw [e,perturbation_smul (energy_tensor_growth _ _ _)]
      rfl }

theorem weighted_propagation_integrable (V : Mat) (hw : MemLp w 2 μ) (K : ComplexSlots J k) :
    Integrable (fun t => w t • propagateSlots V t K) μ :=
  integrable_pi_iff.mpr fun i =>
    (weighted_cont_mem hw (propagate_continuous V K i)).integrable (by norm_num)

/-- Integrate after applying B, using the finite coefficient integral
of (177). Only the time weight needs L² regularity. -/
theorem integrated_wick_force (hw : MemLp w 2 μ) (K : ComplexSlots J k) (x : Ph) :
    let p := fun t => w t*hartreePerturbation cH
      (harmonicTransition U t (energyAppellTensor U ρ K)) x
    Integrable p μ ∧ (∫ t,p t ∂μ)=hartreePerturbation cH
      (energyAppellTensor U ρ (layerIntegral U R w K)) x := by
  intro p
  let A := wickForceAt (k:=k) U cH x
  have hi := weighted_propagation_integrable U hw K
  have e : p=ᵐ[μ] fun t => A (w t • propagateSlots U t K) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold p
    rw [harmonic_wick_transition hν hg he hs ht.1,map_smul]
    rfl
  exact ⟨(A.integrable_comp hi).congr e.symm,
    (integral_congr_ae e).trans (A.integral_comp_comm hi)⟩

end
end SlabHeat3D
