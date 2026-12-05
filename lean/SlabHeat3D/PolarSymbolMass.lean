import SlabHeat3D.PolynomialPacketAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle

/-- R6 after (50), in the original position/momentum energy basis. -/
def polarSymbol (f : Bool → ℂ) (i j : Bool) :=
  ∑ s,f s*energyPolar s i*conj (energyPolar s j)

theorem polar_inner (s t : Bool) :
    (∑ i,conj (energyPolar t i)*energyPolar s i)=if s=t then 1 else 0 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  cases s <;> cases t <;>
    simp only [Fintype.sum_bool,energyPolar,Bool.false_eq_true,if_false,if_true,map_div₀,
      Complex.conj_ofReal,map_one,map_neg,Complex.conj_I,div_mul_div_comm,e,neg_neg] <;>
    norm_num [Complex.I_mul_I]

theorem polar_symbol_action (f : Bool → ℂ) (s i : Bool) :
    (∑ j,polarSymbol f i j*energyPolar s j)=f s*energyPolar s i := by
  simp only [polarSymbol,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,←mul_sum,polar_inner]
  simp

private theorem polar_row_energy (v : Bool → ℂ) :
    (∑ s,‖∑ j,v j*energyPolar s j‖^2)=∑ j,‖v j‖^2 := by
  apply Complex.ofReal_injective
  have e (a : ℂ) : (‖a‖:ℂ)^2=a*conj a := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; norm_cast
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,e,map_sum,map_mul,sum_mul_sum,
    mul_mul_mul_comm (v _) (energyPolar _ _) (conj (v _))]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp_rw [←mul_sum,polar_pair]
  simp

/-- Both polarizations are summed, with no extra factor 1/2. -/
theorem polar_matrix_energy (A : Bool → Bool → ℂ) :
    (∑ s,∑ i,‖∑ j,A i j*energyPolar s j‖^2)=∑ i,∑ j,‖A i j‖^2 := by
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => polar_row_energy (A i))

theorem symbol_packet_difference (u : N → ℂ) (q : Ω) (f : Bool → ℂ) (A : Bool → Bool → ℂ) :
    symbolPacket u q (fun i j => polarSymbol f i j-A i j)=
      f q.1.2.2 • slabPacket u q-symbolPacket u q A := by
  funext a
  simp only [symbolPacket,spatialLift,sub_mul,sum_sub_distrib,polar_symbol_action,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,slabPacket]
  ring

end
end SlabHeat3D
