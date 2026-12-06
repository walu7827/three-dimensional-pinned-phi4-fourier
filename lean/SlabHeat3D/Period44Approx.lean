import SlabHeat3D.Period44Tail
import SlabHeat3D.Period44Diagonal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "P₀" => barePeriodic ν n M
local notation "Vol" => slabVolume n M
local notation "L₀" => (1+1/ν^2)

def walkError44 (ν : ℝ) (k : ℕ) :=
  30*(2*(1+1/ν^2))^4*(stepRatio44 ν^k*(1+1/ν^2))

theorem walk44_small (p : 0<ν) : Tendsto (walkError44 ν) atTop (𝓝 0) := by
  have q := step44_ratio p
  simpa only [zero_mul,mul_zero,walkError44] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one q.1 q.2).mul_const L₀).const_mul (30*(2*L₀)^4)

theorem walk44_approx (p : 0<ν) (k : ℕ) :
    RowHSApprox Vol (complexStiffness P₀⁻¹) (complexStiffness (paths44 ν k))
      (2*L₀) (stepRatio44 ν^k*L₀) := by
  have g := walk44_green_frame (n:=n) (M:=M) p
  have t := walk44_tail (n:=n) (M:=M) p k
  have r := step44_ratio p
  have h : stepRatio44 ν^k*L₀≤L₀ :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ r.1 r.2.le)
  have f : ReturnFrame (fun i j => complexStiffness P₀⁻¹ i j-
      complexStiffness (paths44 ν k) i j) (stepRatio44 ν^k*L₀) := by
    intro z
    simpa only [complexStiffness,Matrix.map_apply,Matrix.sub_apply,Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub] using t z
  refine ⟨by positivity,?_,?_,?_⟩
  · intro z
    exact (g z).trans (mul_le_mul_of_nonneg_right (by linarith [show 0≤L₀ by positivity]) (coeff_nonneg _))
  · intro z
    have d := (coeff_sub _ _).trans (add_le_add (g z) (f z))
    simp only [mul_sub,sum_sub_distrib,Pi.sub_def,sub_sub_cancel] at d
    exact d.trans (by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (coeff_nonneg _))
  · refine (period44_volume _).trans (energy_op_bound _
      (mul_nonneg (pow_nonneg r.1 _) (by positivity)) ?_)
    intro z
    simpa only [Pi.sub_apply,mul_comm] using f z

/-- Uniform finite-displacement approximation of the actual block.
First fix the path cutoff, then grow both periods, then remove the cutoff. -/
theorem period44_paths (hp : 0<ε) (k : ℕ) :
    rowGap Vol (scaledPosition44 U ν ε) (positionLead44 (paths44 ν k))≤
      periodError44 ν ε n+walkError44 ν k :=
  (period44_triangle _ (positionLead44 P₀⁻¹) _).trans (add_le_add
    (period44_position hν he hs hp) (period44_product (walk44_approx hν k)))

end
end SlabHeat3D.EulerSum
