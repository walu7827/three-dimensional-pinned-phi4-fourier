import SlabHeat3D.BareFourthForce
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M

variable {d : ℕ}

/-- Standard Gaussian Wick evaluation in the energy coordinates of R9.
The measure is exactly the one used in normalWickPair. -/
def normalTensorRead (z : J → ℝ) : ComplexSlots J d →ₗ[ℂ] ℂ where
  toFun K := ∑ a, (appellCoefficient (energyNormal J)
    (fun i (y : EuclideanSpace ℝ J) => y (a i)) univ (WithLp.toLp 2 z) : ℂ)*K a
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_left_comm _ c]

/-- Change only the coordinates of a standard Gaussian Wick polynomial.
This uses equality of every labelled moment under the chart law. -/
theorem normal_tensor_chart (V : Matrix I I ℝ) (ρ : Measure Ph)
    (h : MeasurePreserving (fun x => WithLp.toLp 2 (energyChart V x)) ρ (energyNormal J))
    (K : ComplexSlots J d) (x : Ph) :
    normalTensorRead (energyChart V x) K=energyAppellTensor V ρ K x := by
  let g := fun x => WithLp.toLp 2 (energyChart V x)
  have e (a : Fin d → J) :
      labelMoment (energyNormal J) (fun i (y : EuclideanSpace ℝ J) => y (a i))=
        labelMoment ρ (fun i y => energyChart V y (a i)) := by
    funext b
    let F := fun y : EuclideanSpace ℝ J => ∏ i ∈ b,y (a i)
    have c : Continuous F := by unfold F; fun_prop
    change (∫ y,F y ∂energyNormal J)=∫ y,F (g y) ∂ρ
    rw [←h.map_eq,integral_map h.measurable.aemeasurable c.aestronglyMeasurable]
  unfold energyAppellTensor
  change (∑ a,(appellCoefficient (energyNormal J)
    (fun i (y : EuclideanSpace ℝ J) => y (a i)) univ (WithLp.toLp 2 (energyChart V x)):ℂ)*K a)=_
  apply sum_congr rfl
  intro a _
  rw [energyAppell,appellCoefficient,e,appellCoefficient]
  rfl

/-- Pull the existing fourth Wick formula through its exact chart law.
The auxiliary chart disappears pointwise before evaluating the bare flow. -/
theorem normal_fourth_read (V : Matrix I I ℝ) (p q : J → ℝ) (x : Ph) :
    normalTensorRead (energyChart V x) (attachThree p (fourthSingle q))=
      (returnFourth V p q x:ℂ) := by
  have s : (3:ℝ)*0<1^4 := by norm_num
  let D := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) s
  let y := decodeEnergy D⁻¹ (energyChart V x)
  have e : energyChart D y=energyChart V x :=
    chart_decode_energy _ _ (physical_energy_root_inverse zero_lt_one zero_le_one (le_refl (0:ℝ)) s).2.1 _
  have h := normal_tensor_chart D (referenceGibbs D)
    (chart_normal_map zero_lt_one zero_le_one (le_refl (0:ℝ)) s)
    (attachThree p (fourthSingle q)) y
  rw [e,fourth_tensor_read zero_lt_one (le_refl (0:ℝ)) s] at h
  unfold D at e
  simpa only [returnFourth,recordWick,chart_read_value,e] using h

end
end SlabHeat3D
