import SlabHeat3D.JointFourBound
import SlabHeat3D.DampedSwap
import SlabHeat3D.AveragedDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

def jointCosine (ν ℓ l q : ℝ) (s : FourSigns) (u : ℝ) :=
  ∫ z,(Real.cos (u*jointPhase ν s z):ℂ)*jointAmplitude ν ℓ l q s z ∂positionWaveLaw

theorem averaged_four_product {ν : ℝ} (p : 0<ν) (ℓ l q u : ℝ) :
    averagedFour ν ℓ l q u=(-3/32:ℂ)*∑ s,jointCosine ν ℓ l q s u := by
  have a (s : FourSigns) : Integrable
      (fun z : PositionWaves => fourCosTerm ν u ℓ l q z.1 s z.2) (cellLaw.prod freeLaw) :=
    cosine_integrable (joint_amplitude_integrable p ℓ l q s) (joint_phase_cont ν s) u
  have e : averagedFour ν ℓ l q u=∫ X,fourCosIntegral ν u ℓ l q X ∂cellLaw := by
    rw [averagedFour,cellLaw,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  unfold fourCosIntegral
  rw [integral_const_mul,integral_finset_sum _ (fun s _ => (a s).integral_prod_left)]
  exact congrArg (fun z : ℂ => (-3/32:ℂ)*z)
    (sum_congr rfl fun s _ => (integral_prod _ (a s)).symm)

theorem averaged_four_cont {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) :
    Continuous (averagedFour ν ℓ l q) := by
  rw [funext (averaged_four_product p ℓ l q)]
  exact continuous_const.mul (continuous_finset_sum _ fun s _ =>
    cosine_average_cont (joint_amplitude_integrable p ℓ l q s) (joint_phase_cont ν s))

end
end SlabHeat3D
