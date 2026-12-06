import SlabHeat3D.MirrorReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "I" => Site n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

open scoped ComplexConjugate

private def density (x : Ph) :=
  ENNReal.ofReal ((W).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)*
    Real.exp (-(x.1 ⬝ᵥ (physicalHartree n M p zero_le_one he s *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2))

private theorem density_meas : Measurable (density (n:=n) (M:=M) p he s) := by
  unfold density dotProduct Matrix.mulVec
  fun_prop

theorem return_reference_sign :
    MeasurePreserving (fun x : Ph => -x) ρ ρ := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  have v := Measure.measurePreserving_neg (volume : Measure (Field n M))
  have m : MeasurePreserving (fun x : Ph => -x) volume volume := v.prod v
  have h := map_weight volume m.measurable (density_meas p he s)
  have eq : (fun x : Ph => density p he s (-x))=density p he s := by
    funext x
    simp [density,mulVec_neg]
  rw [reference_density p zero_le_one he s]
  rw [eq,m.map_eq] at h
  exact ⟨m.measurable,h⟩

/-- Equality in the reference law identifies the actual polynomial
used in the true Gibbs pairing. -/
theorem return_reference_zero {f : Ph → ℂ} (c : Continuous f) (a : f ∈ orthogonalTests ρ f) :
    f=0 := by
  obtain ⟨i,h⟩ := complex_square_real a.1
  have z := a.2
  rw [h,Complex.ofReal_eq_zero] at z
  have b := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i).mp z
  rw [reference_density p zero_le_one he s] at b
  have d := (physical_energy_root_posDef (n:=n) (M:=M) p zero_le_one he s).det_pos
  have v : (fun x => ‖f x‖^2) =ᵐ[volume] 0 := by
    filter_upwards [(ae_withDensity_iff (density_meas p he s)).mp b] with x hx
    apply hx
    unfold density
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have e' := Measure.eq_of_ae_eq v (c.norm.pow 2) continuous_zero
  funext x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun e' x))

omit [NeZero M] in
theorem return_ortho_swap {m : Measure Ph} {f g : Ph → ℂ} (a : f ∈ orthogonalTests m g) :
    g ∈ orthogonalTests m f := by
  have i : Integrable (fun x => conj (conj (f x)*g x)) m :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp a.1
  have h := integral_conj (μ:=m) (f:=fun x => conj (f x)*g x)
  rw [a.2,map_zero] at h
  constructor
  · simpa [mul_comm] using i
  · simpa [mul_comm] using h

end
end SlabHeat3D
