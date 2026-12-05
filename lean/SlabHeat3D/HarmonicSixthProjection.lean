import SlabHeat3D.HarmonicRise
import SlabHeat3D.LabelledDensity
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}
open scoped ComplexConjugate
local notation "cH" => hartreeProfile n M hν hg he hs

/-- The two physical B actions, with the complete reference transition
between them, before the time integral of R13 (110). -/
def secondCollision (V : Mat) (c : Field n M) (f : Ph → ℂ) (s : ℝ) :=
  hartreePerturbation c (harmonicTransition V s (hartreePerturbation c f))

/-- R14 §1 and R15 (130). Only the propagated fourth grade contributes
to the sixth. Both minus signs and all four differentiated labels are
included in the displayed tensor. -/
theorem harmonic_sixth_projection (ht : 0≤t) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) :
    IsTopWickProjection U (secondCollision U cH (energyAppellTensor U ρ (halfSlots H)) t)
      (symSlots (labelledSixth U H t)) := by
  have h : IsTopWickProjection U (energyAppellTensor U ρ (halfSlots H)) (halfSlots H) :=
    harmonic_projection_of_lower hν hg he hs (by rw [sub_self]; exact Submodule.zero_mem _)
  rw [←labelled_sixth_eq U sym]
  exact harmonic_force_rise hν hg he hs
    (harmonic_propagate_top hν hg he hs ht (harmonic_force_rise hν hg he hs h))

theorem face_sixth_projection (ht : 0≤t) (η : ℝ) :
    IsTopWickProjection U (secondCollision U cH (fun x =>
      ∫ s in Ioi 0,portPhase (η/n) s*harmonicTransition U s (fun y => (sigma y.2:ℂ)) x) t)
      (symSlots (labelledSixth U (faceHessian U (η/n)) t)) := by
  simp_rw [fun x => (harmonic_face_input hν hg he hs η x).2]
  exact harmonic_sixth_projection hν hg he hs ht (face_hessian_symmetric _ _)

theorem bulk_sixth_projection (ht : 0≤t) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a)
    (B η : ℝ) :
    IsTopWickProjection U (secondCollision U cH (fun x =>
      (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),portPhase (η/n) s*
        harmonicTransition U s (fun y => wickTwo H (energyChart U y)) x)) t)
      (symSlots (labelledSixth U (bulkHessian U H B (η/n)) t)) := by
  simp_rw [fun x => (harmonic_bulk_input hν hg he hs H B η x).2]
  exact harmonic_sixth_projection hν hg he hs ht (bulk_hessian_symmetric sym _ _ _)

end
end SlabHeat3D
