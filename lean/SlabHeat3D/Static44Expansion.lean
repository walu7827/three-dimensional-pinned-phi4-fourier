import SlabHeat3D.Static44Ward
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs

/-- R14 §4, the static input shared by the two same-site terms of (125).
The error is in operator norm before taking diagonals or applying the drift. -/
theorem r14_scaled_gap (hp : 0<ε) :
    ‖energyOp (fun i j =>
      delta44 U ν ε (.inl i) (.inl j)/(ε:ℂ)^2-
      ((6*(K⁻¹*(cubeGreen44 K⁻¹*K⁻¹)) i j:ℝ):ℂ))‖≤
        (1/ν^2)*(ε*staticCost44 ν) := by
  have g : ArrayOperatorBound (fun i j => K⁻¹ i j) (1/ν^2) := by
    intro x
    have h := open_hartree_inverse_length hν zero_le_one he
      (fun i => ((physical_hartree_self_consistent hν zero_le_one he hs).1 i).1.le) x
    have a := pow_le_pow_left₀ (show 0≤legLength _ from Real.sqrt_nonneg _) h 2
    rw [leg_length_sq,mul_pow,leg_length_sq] at a
    simpa only [legMass,Matrix.mulVec,dotProduct,physicalHartree] using a
  let E := arrayCompose (fun i j => K⁻¹ i j) (fun i j => forceMoment44 C ν ε i j/ε+
    6*(cubeGreen44 K⁻¹*K⁻¹) i j)
  have a : ArrayOperatorBound (fun i j => -E i j) ((1/ν^2)*(ε*staticCost44 ν)) := by
    intro x
    simpa only [E,neg_mul,sum_neg_distrib,neg_sq] using
      array_compose_bound g (static44_operator hν he hs hp) x
  have e (i j : S) : delta44 U ν ε (.inl i) (.inl j)/(ε:ℂ)^2-
      ((6*(K⁻¹*(cubeGreen44 K⁻¹*K⁻¹)) i j:ℝ):ℂ)=((-E i j:ℝ):ℂ) := by
    rw [(static44_blocks hν he hs i j).1]
    norm_cast
    rw [Matrix.mul_apply,Matrix.mul_apply (M:=K⁻¹)]
    simp only [E,arrayCompose,Matrix.of_apply,mul_sum,sum_div,
      ←sum_neg_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    field_simp
    ring
  simp_rw [e]
  have p : 0≤(1/ν^2)*(ε*staticCost44 ν) :=
    mul_nonneg (by positivity) (mul_nonneg he (abs_nonneg _))
  exact energy_op_bound _ p (fun z => coeff_of_square p (array_bound_complex a z))

end
end SlabHeat3D.EulerSum
