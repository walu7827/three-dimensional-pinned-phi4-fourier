import SlabHeat3D.PolynomialHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

/-- R12 §5 uses the same position and the opposite three frequencies
for the negative branch. The input here is already mirror odd when used there. -/
def branchAmplitude (a : PacketPoint → ℂ) (x : PacketPoint) (s : Bool) :=
  if s then a x else a (x.1,-x.2.1,-x.2.2.1,-x.2.2.2)

def branchMatrix (a : PacketPoint → ℂ) (x : PacketPoint) :=
  polarSymbol (branchAmplitude a x)

theorem polar_symbol_energy (v : Bool → ℂ) :
    (∑ i,∑ j,‖polarSymbol v i j‖^2)=∑ s,‖v s‖^2 := by
  rw [←polar_matrix_energy]
  apply sum_congr rfl
  intro s _
  have h (i : Bool) : ‖energyPolar s i‖^2=(1:ℝ)/2 := by
    cases s <;> cases i <;> simp [energyPolar,Real.sq_sqrt]
  simp only [polar_symbol_action,norm_mul,mul_pow,h]
  rw [Fintype.sum_bool]
  ring

def branchPower (a : PacketPoint → ℂ) (s : Bool) (q : FrameSpace) :=
  ‖a (branchPoint s q.1 q.2)‖^2

theorem branch_energy_density (a : PacketPoint → ℂ) (q : FrameSpace) :
    matrixEnergyDensity (branchMatrix a) q=branchPower a true q+branchPower a false q := by
  rw [matrixEnergyDensity,branchMatrix,polar_symbol_energy,Fintype.sum_bool]
  rfl

theorem branch_power_measurable {a : PacketPoint → ℂ} (ha : Continuous a) (s : Bool) :
    Measurable (branchPower a s) := by
  apply Continuous.measurable
  unfold branchPower
  cases s <;> simp only [branchPoint,if_true,Bool.false_eq_true,if_false] <;> fun_prop

theorem branch_matrix_energy {a : PacketPoint → ℂ} (ha : Continuous a)
    (hi : Integrable (matrixEnergyDensity (branchMatrix a)) frameLaw) :
    matrixSymbolEnergy (branchMatrix a)=2*symbolEnergy a := by
  have i (s : Bool) : Integrable (branchPower a s) frameLaw := by
    apply hi.mono' (branch_power_measurable ha s).aestronglyMeasurable
    filter_upwards with q
    have hp : 0≤branchPower a s q := sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hp,branch_energy_density]
    cases s
    · exact le_add_of_nonneg_left (show 0≤branchPower a true q from sq_nonneg _)
    · exact le_add_of_nonneg_right (show 0≤branchPower a false q from sq_nonneg _)
  have e (s : Bool) : (∫ q,branchPower a s q ∂frameLaw)=
      ∫ k,cubeEnergy (a ∘ branchPoint s k) ∂waveHaar :=
    frame_iterated_integral (i s)
  unfold matrixSymbolEnergy
  simp_rw [branch_energy_density]
  rw [integral_add (i true) (i false),e,e,two_mul (symbolEnergy a)]
  simp_rw [negative_branch_energy]
  unfold symbolEnergy waveHaar
  exact congrArg (_ + ·) (integral_neg_eq_self (fun k => cubeEnergy (a ∘ branchPoint true k)) _)

end
end SlabHeat3D
