import SlabHeat3D.LagPositive
import BrownianMotion.Gaussian.ProjectiveLimit
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

open ProbabilityTheory
abbrev LagPoint (n M : ℕ) := ℝ × Site n M
local notation "P" => LagPoint n M

def lagKernel (V : VType) (a b : P) := lagCov V (a.1-b.1) a.2 b.2

def lagBlock (V : VType) (s : Finset P) : Matrix s s ℝ :=
  fun a b => lagKernel V a.val b.val

def lagMarginal (V : VType) (s : Finset P) : Measure (s → ℝ) :=
  (multivariateGaussian 0 (lagBlock V s)).map (MeasurableEquiv.toLp 2 (s → ℝ)).symm

instance lagMarginal_probability (V : VType) (s : Finset P) :
    IsProbabilityMeasure (lagMarginal V s) := by
  unfold lagMarginal
  exact Measure.isProbabilityMeasure_map (by fun_prop)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem block_positive (s : Finset P) : (lagBlock U s).PosSemidef :=
  lag_positive hν hg hε hs (fun a : s => a.val.1) (fun a : s => a.val.2)

theorem lag_projective : IsProjectiveMeasureFamily (α := fun _ : P => ℝ) (lagMarginal U) := by
  intro s t h
  unfold lagMarginal
  rw [Measure.map_map (Finset.measurable_restrict₂ _) (by fun_prop)]
  have e := measurePreserving_restrict₂_multivariateGaussian (μ := 0) (block_positive hν hg hε hs s) h
  have m : MeasurePreserving (EuclideanSpace.restrict₂ h)
      (multivariateGaussian 0 (lagBlock U s)) (multivariateGaussian 0 (lagBlock U t)) := e
  rw [←m.map_eq,Measure.map_map (by fun_prop) m.measurable]
  rfl

/-- One law on the cylinder sigma algebra of all real times and all slab
sites. No continuity of the coordinate sample is assumed here. -/
def lagFieldLaw : Measure (P → ℝ) :=
  projectiveLimit (lagMarginal U) (lag_projective hν hg hε hs)

instance lagField_probability : IsProbabilityMeasure (lagFieldLaw (n := n) (M := M) hν hg hε hs) :=
  isProbabilityMeasure_projectiveLimit (lag_projective hν hg hε hs)

def lagSample (s : Finset P) (x : P → ℝ) : EuclideanSpace ℝ s :=
  (MeasurableEquiv.toLp 2 (s → ℝ)) (s.restrict x)

theorem lag_sample_map (s : Finset P) :
    MeasurePreserving (lagSample s) (lagFieldLaw hν hg hε hs) (multivariateGaussian 0 (lagBlock U s)) := by
  have m : MeasurePreserving s.restrict (lagFieldLaw hν hg hε hs) (lagMarginal U s) :=
    ⟨s.measurable_restrict,isProjectiveLimit_projectiveLimit (lag_projective hν hg hε hs) s⟩
  have e : MeasurePreserving (MeasurableEquiv.toLp 2 (s → ℝ)).symm
      (multivariateGaussian 0 (lagBlock U s)) (lagMarginal U s) :=
    ⟨MeasurableEquiv.measurable _,rfl⟩
  exact (e.symm _).comp m


end
end SlabHeat3D
