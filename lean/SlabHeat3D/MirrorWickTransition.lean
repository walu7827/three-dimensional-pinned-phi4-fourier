import SlabHeat3D.DiagramTransition
import SlabHeat3D.MirrorReference
import SlabHeat3D.SourceMirror
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

variable {k : ℕ}
local notation "Labels" => Fin k → J

private def flipLabels : (Fin k → J) ≃ (Fin k → J) :=
  Equiv.arrowCongr (Equiv.refl _) packetMirror

omit [NeZero M] in
private theorem twice (a : Labels) : flipLabels (flipLabels a)=a :=
  funext fun i => packet_mirror_twice (a i)

private theorem reflected_appell (a : Labels) (x : Ph) :
    energyAppell U H a (slabReflection x)=energyAppell U H (flipLabels a) x := by
  let f := fun i y => energyChart U y (a i)
  let g := fun i y => energyChart U y (flipLabels a i)
  have e (i) (y : Ph) : f i (slabReflection y)=g i y :=
    congrFun (energy_chart_mirror hν zero_le_one he hs y) (a i)
  have m : labelMoment H f=labelMoment H g := by
    funext b
    have t := (mirror_reference (n:=n) (M:=M) hν he hs).hasLaw.integral_comp
      (linear_label_growth (fun i => energyLeg U (a i)) b).1.continuous.aestronglyMeasurable
    change (∫ y,∏ i ∈ b,f i (slabReflection y) ∂H)=labelMoment H f b at t
    simp_rw [e] at t
    exact t.symm
  change appellCoefficient H f univ (slabReflection x)=appellCoefficient H g univ x
  simp only [appellCoefficient,subsetProduct,m,labelProduct,e]

private theorem reflected_tensor (K : ComplexSlots J k) :
    energyAppellTensor U H K ∘ slabReflection=energyAppellTensor U H (K ∘ flipLabels) := by
  funext x
  rw [Function.comp_apply,energyAppellTensor,energyAppellTensor,←(flipLabels (n:=n) (M:=M) (k:=k)).sum_comp]
  simp only [reflected_appell hν he hs,twice,Function.comp_apply]

private theorem reflected_propagation (K : ComplexSlots J k) (t : ℝ) :
    propagateSlots U t (K ∘ flipLabels)=propagateSlots U t K ∘ flipLabels := by
  funext a
  rw [Function.comp_apply,propagateSlots,propagateSlots,←(flipLabels (n:=n) (M:=M) (k:=k)).sum_comp]
  apply sum_congr rfl
  intro b _
  rw [Function.comp_apply,twice]
  have e (i) : coefficientEntry U t (a i) (flipLabels b i)=
      coefficientEntry U t (flipLabels a i) (b i) := by
    have u := coefficient_mirror hν he hs t (packetMirror (a i)) (b i)
    rw [packet_mirror_twice] at u
    exact u
  simp only [tensorEntry,e]

/-- Reflection commutes with the actual bath average on every
harmonic Wick tensor. No parity of the individual tensor is required. -/
theorem reflected_transition (K : ComplexSlots J k) {t : ℝ} (ht : 0≤t) :
    harmonicTransition U t (energyAppellTensor U H K ∘ slabReflection)=
      harmonicTransition U t (energyAppellTensor U H K) ∘ slabReflection := by
  rw [reflected_tensor hν he hs,harmonic_wick_transition hν zero_le_one he hs ht,
    harmonic_wick_transition hν zero_le_one he hs ht,reflected_tensor hν he hs,
    reflected_propagation hν he hs]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (X : WickDiagram n M (Fin k) V E)

theorem diagram_reflection {t : ℝ} (ht : 0≤t) :
    harmonicTransition U t (X.test U ∘ slabReflection)=
      harmonicTransition U t (X.test U) ∘ slabReflection := by
  rw [diagram_inverse_chart hν he hs X,reflected_transition hν he hs _ ht]

theorem reflected_path_integrable {t : ℝ} (ht : 0≤t) (x : Ph) :
    Integrable (fun w => X.test U (slabReflection (referencePath U (x,w) t))) (bathLaw M) := by
  change Integrable (fun w => (X.test U ∘ slabReflection) (referencePath U (x,w) t)) _
  rw [diagram_inverse_chart hν he hs X,reflected_tensor hν he hs]
  exact harmonic_wick_integrable hν zero_le_one he hs ht _ x

end
end SlabHeat3D.EulerSum
