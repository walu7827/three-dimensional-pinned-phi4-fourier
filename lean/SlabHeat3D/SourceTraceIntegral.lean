import SlabHeat3D.SourceHarmonicRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

private def traceWeight (H : Quad) (i j : J) : ℂ :=
  (1/2:ℂ)*((1/slabVolume n M:ℝ):ℂ)*(momentumSign i:ℂ)*(momentumSign j:ℂ)*H i j

private theorem trace_sum (A H : Quad) :
    reversedQuadraticTrace A H=∑ i,∑ j,traceWeight H i j*A i j := by
  simp only [reversedQuadraticTrace,Complex.real_smul,mul_sum,traceWeight]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

/-- Absolute integrability is needed only on each fixed slab at this
step. The size-independent frequency domination is in source_trace_bound. -/
theorem harmonic_source_transform (H : Quad) :
    let R := harmonicSourcePair ν ε W (fun y => wickTwo H (energyChart W y))
    IntegrableOn R (Ioi 0) ∧ ∀ ξ : ℝ,
      (∫ t in Ioi 0,portPhase ξ t*R t)=reversedQuadraticTrace (faceHessian W ξ) H := by
  intro R
  let D := fun i j t => traceWeight H i j*faceTimeHessian W t i j
  have d (i j) : IntegrableOn (D i j) (Ioi 0) :=
    (face_time_integrable hν unitSpring he hs i j).const_mul _
  have e : R=ᵐ[volume.restrict (Ioi 0)] fun t => ∑ i,∑ j,D i j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (harmonic_source_read hν he hs H (le_of_lt ht)).2.trans (trace_sum _ _)
  refine ⟨(integrable_finset_sum univ (fun i _ => integrable_finset_sum univ
    (fun j _ => d i j))).congr e.symm,?_⟩
  intro ξ
  have v (i j) : IntegrableOn (fun t => portPhase ξ t*D i j t) (Ioi 0) := by
    apply (d i j).norm.mono' ((phase_cont ξ).aestronglyMeasurable.mul
      (d i j).aestronglyMeasurable)
    filter_upwards with t
    change ‖portPhase ξ t*D i j t‖≤‖D i j t‖
    rw [norm_mul,port_phase_unit,one_mul]
  have q : (fun t => portPhase ξ t*R t)=ᵐ[volume.restrict (Ioi 0)]
      fun t => portPhase ξ t*∑ i,∑ j,D i j t := (EventuallyEq.refl _ (portPhase ξ)).mul e
  rw [integral_congr_ae q,trace_sum,
    ←integrated_face]
  simp only [mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => v i j))]
  apply sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _ => v i j)]
  apply sum_congr rfl; intro j _
  unfold D integratedHessian
  simp_rw [mul_left_comm (portPhase ξ _) (traceWeight H i j),integral_const_mul]

end
end SlabHeat3D
