import SlabHeat3D.FullIteration
import SlabHeat3D.GibbsReweight
import SlabHeat3D.ReferenceGraph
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
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
local notation "μ₀" => preparedLaw n M ν g ε
local notation "A₀" => actualGraph (n:=n) (M:=M) hν hg he hs
local notation "R₀" => referenceGraph (n:=n) (M:=M) hν hg he hs
local notation "G₀" => remainingGraph (n:=n) (M:=M) hν hg he hs
local notation "D₀" => otherPath (n:=n) (M:=M) hν hg he hs

local notation "ρ" => prepRatio hν hg he hs

theorem graph_preparation_split (s : ℝ) :
    let a := actualPathGraph (n:=n) (M:=M) hν hg he hs s
    let r := referencePathGraph (n:=n) (M:=M) hν hg he hs s
    let f := fun z : Ω => ρ z.1*(a z-r z)
    let d := fun z : Ω => (ρ z.1-1)*r z
    Integrable f (referenceLaw U) ∧ Integrable d (referenceLaw U) ∧
    A₀ s-R₀ s=(∫ z, f z ∂referenceLaw U)+(∫ z, d z ∂referenceLaw U) := by
  intro a r f d
  have h : Integrable a μ₀ ∧ (∫ z, a z ∂μ₀)=A₀ s := actual_graph_integral hν hg he U C₀ s
  have t := prep_transfer hν hg he hs a
  have x := t.1.mp h.1
  have y : Integrable r (referenceLaw U) := (reference_graph_integral hν hg he hs s).1
  have w : Integrable (fun z => ρ z.1*r z) (referenceLaw U) := by
    exact y.bdd_mul ((prep_ratio_continuous hν hg he hs).measurable.comp
      measurable_fst).aestronglyMeasurable (ae_of_all _ (fun z =>
      (Real.norm_of_nonneg (prep_ratio_pos hν hg he hs z.1).le).le.trans
        (prep_ratio_bound hν hg he hs z.1)))
  dsimp only [f,d]
  simp_rw [mul_sub,sub_mul,one_mul]
  refine ⟨x.sub w,w.sub y,?_⟩
  rw [integral_sub x w,integral_sub w y,←h.2,t.2]
  change _-(∫ z, r z ∂referenceLaw U)=_
  ring

theorem physical_graph_split {s : ℝ} (ht : 0≤s) :
    variationCorrelation n M ν g ε s=(∫ z, D₀ s z ∂μ₀)+(A₀ s-R₀ s)+G₀ s+orderedGraph U ε s := by
  rw [(other_path_integral hν hg he hs ht).2,←reference_graph_difference hν hg he hs]
  ring


end
end SlabHeat3D
