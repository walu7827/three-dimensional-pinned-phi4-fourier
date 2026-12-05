import SlabHeat3D.SourceTraceIntegral
import SlabHeat3D.SourceWeight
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

/-- R13 (112) on the harmonic side. The change of order uses
absolute integrability before taking any size limit. -/
theorem harmonic_source_time_integral (H : Quad) {ℓ B : ℝ} {ψ : ℝ → ℂ}
    (β : 𝓢(ℝ,ℂ)) (b : ∀ a : ℝ,0≤a →
      (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) :
    let R := harmonicSourcePair ν ε W (fun y => wickTwo H (energyChart W y))
    IntegrableOn (fun t => sourceTimeTest ℓ B ψ (t/n)*R t) (Ioi 0) ∧
    (∫ t in Ioi 0,sourceTimeTest ℓ B ψ (t/n)*R t)=
      ∫ η,β η*reversedQuadraticTrace (faceHessian W (η/n)) H := by
  intro R
  obtain ⟨ir,v⟩ := harmonic_source_transform hν he hs H
  let F := fun η t => β η*(portPhase (η/n) t*R t)
  have p : Continuous (fun z : ℝ × ℝ => portPhase (z.1/n) z.2) := by
    unfold portPhase
    fun_prop
  have i : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine ((β.integrable.mul_prod ir).bdd_mul p.aestronglyMeasurable
      (Eventually.of_forall fun z => (port_phase_unit _ _).le)).congr ?_
    filter_upwards with z
    simp only [Function.uncurry,F]
    ring
  have e : (fun t => ∫ η,F η t)=ᵐ[volume.restrict (Ioi 0)]
      fun t => sourceTimeTest ℓ B ψ (t/n)*R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have a (η : ℝ) : portPhase (η/n) t=portPhase η (t/n) := by
      unfold portPhase
      rw [show η/n*t=η*(t/n) by ring]
    simp only [F,a,←mul_assoc]
    rw [integral_mul_const,b _ (div_nonneg (le_of_lt ht) (Nat.cast_nonneg _))]
  refine ⟨i.integral_prod_right.congr e,?_⟩
  rw [←integral_congr_ae e,←integral_integral_swap (f:=F) i]
  apply integral_congr_ae
  filter_upwards with η
  unfold F
  rw [integral_const_mul,←v]

end
end SlabHeat3D
