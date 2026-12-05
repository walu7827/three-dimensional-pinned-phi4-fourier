import SlabHeat3D.ReturnFrame
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

theorem return_real_frame (A : I → J → ℝ) {R : ℝ} (p : 0≤R)
    (h : ∀ z,legMass (fun i => z ⬝ᵥ A i)≤R^2*legMass z) :
    ReturnFrame (fun i j => (A i j:ℂ)) R := by
  intro z
  unfold cLength
  rw [←Real.sqrt_sq p,←Real.sqrt_mul (sq_nonneg R)]
  apply Real.sqrt_le_sqrt
  change cMass (complexTrace (fun _ j i => A i j) z 0)≤_
  rw [complex_trace_mass,c_mass_parts,mul_add]
  exact add_le_add (h _) (h _)

theorem return_position_frame :
    ReturnFrame (fun i j => (energyTestRow W (siteTestRow i) j:ℂ)) (1/ν) := by
  apply return_real_frame _ (by positivity)
  intro z
  simp only [return_site_row,dotProduct_comm z,div_pow,one_pow]
  exact physical_position_analysis hν unitSpring he hs z

theorem return_propagated_frame {t : ℝ} (ht : 0≤t) :
    ReturnFrame (fun i j => (oneCoefficientFlow W t (energyTestRow W (siteTestRow i)) j:ℂ))
      (1/ν) := by
  apply return_real_frame _ (by positivity)
  intro z
  simp only [return_site_row,div_pow,one_pow]
  exact physical_propagated_position_analysis hν unitSpring he hs z ht

theorem return_momentum_frame :
    ReturnFrame (fun i : I => (Pi.single (.inr i) 1 : J → ℂ)) 1 := by
  intro z
  rw [one_mul]
  have e (i : I) : (∑ j,z j*(Pi.single (.inr i) 1 : J → ℂ) j)=z (.inr i) := by
    simp [Pi.single_apply,mul_ite]
  simp_rw [e]
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => sq_nonneg ‖z (.inl i)‖)

theorem return_flowed_frame {A : Quad} {K t : ℝ} (p : 0≤K) (a : PairBound A K) (ht : 0≤t) :
    ReturnFrame (flowedMomentumRow W A t) K := by
  have b : ReturnFrame (fun i : I => A (.inr i)) K := by
    intro z
    have h := matrix_pair_action (A:=Matrix.of A) p a z
    apply le_trans _ h
    apply Real.sqrt_le_sqrt
    unfold cMass
    rw [Fintype.sum_sum_type]
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm (z _)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have c : ReturnFrame (fun j v => (coefficientEntry W t j v:ℂ)) 1 := by
    apply return_frame_flip zero_le_one (A:=fun v j => (coefficientEntry W t j v:ℂ))
    intro z
    simpa only [mul_comm] using
      transpose_coeff_bound zero_le_one (coefficient_array_contract hν unitSpring he hs ht) z
  simpa only [mul_one,flowedMomentumRow,mul_comm] using
    return_frame_join p zero_le_one b c

end
end SlabHeat3D
