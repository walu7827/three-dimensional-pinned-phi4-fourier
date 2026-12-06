import SlabHeat3D.ReferenceProjection
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "P" => LagPoint n M

def energySample (V : Matrix I I ℝ) (z : PreparedSample n M) : DriveSample n M :=
  (WithLp.toLp 2 (encodePhase V z.1),z.2)

def referenceField (V : Matrix I I ℝ) (z : PreparedSample n M) (a : P) :=
  (referencePath V z a.1).1 a.2

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

theorem reference_probability : IsProbabilityMeasure (referenceLaw U) := by
  rw [←(reference_sample_map hν hg he hs).map_eq]
  exact Measure.isProbabilityMeasure_map (reference_sample_map hν hg he hs).measurable.aemeasurable

theorem physical_energy_sample (z : PreparedSample n M) : physicalSample U (energySample U z)=z :=
  Prod.ext (decode_encode hν hg he hs z.1) rfl

theorem energy_physical_sample (w : DriveSample n M) : energySample U (physicalSample U w)=w := by
  refine Prod.ext ?_ rfl
  exact congrArg (WithLp.toLp 2) (encode_decode hν hg he hs (fun j => w.1 j))

theorem energy_sample_map : MeasurePreserving (energySample U) (referenceLaw U) (driveLaw n M) := by
  have m : Measurable (energySample U) :=
    (((MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      ((encodePhase U).continuous.measurable.comp measurable_fst))).prodMk measurable_snd
  refine ⟨m,?_⟩
  have k := reference_sample_map (n:=n) (M:=M) hν hg he hs
  rw [←k.map_eq,Measure.map_map m k.measurable,
    show energySample U ∘ physicalSample U=id from funext (energy_physical_sample hν hg he hs),
    Measure.map_id]

theorem reference_field_ae :
    ∀ᵐ z ∂referenceLaw U, referenceField U z=driveField U (energySample U z) := by
  filter_upwards [(energy_sample_map hν hg he hs).quasiMeasurePreserving.ae
    (reference_projection_ae hν hg he hs)] with z hz
  funext a
  have k := hz a.1 a.2
  rw [physical_energy_sample hν hg he hs] at k
  exact k

theorem reference_forward_law :
    (referenceLaw U).map (fun z => forwardPart (referenceField U z))=(Λ).map forwardPart := by
  have m := energy_sample_map (n:=n) (M:=M) hν hg he hs
  have p := forward_law (n:=n) (M:=M) hν hg he hs
  rw [←p.map_eq,←m.map_eq,Measure.map_map p.measurable m.measurable]
  exact Measure.map_congr ((reference_field_ae hν hg he hs).mono fun z h =>
    congrArg forwardPart h)


end
end SlabHeat3D
