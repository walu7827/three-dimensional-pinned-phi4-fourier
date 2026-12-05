import SlabHeat3D.MacroWeightEstimate
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable {T : ℝ} {b : ℝ → ℂ}

include hn in
/-- For (186) we also need the integrability of the intermediate
orthogonal reads. At fixed time use the actual complex linear endpoint
map, then integrate each coordinate over the full nonlinear source. -/
theorem late_physical_read (ht : 0≤T) {x : ℝ → ComplexSlots J (k+1)}
    (h : ∀ v,LatePhaseZero b n T (fun η => x η v)) :
    LatePhaseZero b n T (fun η =>
      sourceRead ν g ε T (η/n) (physicalGrade hν hg he U (x η))) := by
  classical
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  let p := fun (v : Fin (k+1) → J) t =>
    gradeEndpointMap hν hg he hn U t (Pi.single v 1)
  have cp (v) : Continuous (p v) := (reversed_trace hν hg he hn
    (temperate_complex_mem hν hg he (grade_growth
      (physical_grade_spec hν hg he U (Pi.single v 1)))) 0).1
  have ip (v) : Integrable (p v) m := ((cp v).intervalIntegrable (μ:=volume) 0 T).1
  have pos : ∀ᵐ t ∂m,0≤t := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1.le
  let a := fun v (η : ℝ) => (∫ t,portPhase (η/n) t*p v t ∂m)*x η v
  have q (v) : LatePhaseZero b n T (a v) := (h v).delay pos (ip v)
  have e (η t : ℝ) : truePair ν g ε (physicalGrade hν hg he U (x η)) t=
      ∑ v,p v t*x η v := linear_coordinates (gradeEndpointMap hν hg he hn U t) (x η)
  have eq (η : ℝ) : sourceRead ν g ε T (η/n) (physicalGrade hν hg he U (x η))=
      (slabVolume n M:ℂ)⁻¹*∑ v,a v η := by
    rw [source_read_time hν hg he hn _ ht (temperate_complex_mem hν hg he
      (grade_growth (physical_grade_spec hν hg he U _))),intervalIntegral.integral_of_le ht,
      div_eq_inv_mul]
    congr 1
    simp only [e,mul_sum,←mul_assoc,a,←integral_mul_const]
    apply integral_finset_sum
    intro v _
    exact (((phase_cont (η/n)).mul (cp v)).intervalIntegrable (μ:=volume) 0 T).1.mul_const _
  simp_rw [eq]
  exact (late_phase_sum univ a (fun v _ => q v)).scale _

include hn in
theorem incoming_read_integrable (ht : 0≤T) (R : ℕ → ℝ) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    {K : ℝ → ComplexSlots J 2} (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) (j : ℕ) :
    Integrable (fun η => b η*incomingRead hν hg he (η/n) hs R w (K η) T j) :=
  (late_physical_read hν hg he hn hs ht (late_raise U⁻¹ (late_iterates U R hw h j))).integrable

end
end SlabHeat3D
