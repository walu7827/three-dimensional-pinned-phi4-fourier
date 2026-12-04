import SlabHeat3D.ReferenceLaw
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

/-- Both chains use the same solution of the physical reference equation. -/
def referencePathGraph (u : ℝ) (z : PreparedSample n M) :=
  pairedGraph U ε (fun a b c d => centeredFour (fun p : P => C₀ p.2)
    a b c d (referenceField U z)) u

def referenceGraph (u : ℝ) :=
  ∫ z, referencePathGraph hν hg he hs u z ∂referenceLaw U

theorem reference_graph_integral (u : ℝ) :
    Integrable (referencePathGraph hν hg he hs u) (referenceLaw U) ∧
    referenceGraph (n:=n) (M:=M) hν hg he hs u=driveGraph (n:=n) (M:=M) hν hg he hs u := by
  have e : (fun z => pathGraph hν hg he hs u (energySample U z))=ᵐ[referenceLaw U]
      referencePathGraph hν hg he hs u := by
    filter_upwards [reference_field_ae hν hg he hs] with z hz
    unfold referencePathGraph
    rw [hz]
    rfl
  obtain ⟨i,k⟩ := sample_integral (energy_sample_map (n:=n) (M:=M) hν hg he hs)
    (path_graph_integrable hν hg he hs u)
  exact ⟨i.congr e,(integral_congr_ae e.symm).trans k⟩

theorem reference_graph_eq :
    referenceGraph (n:=n) (M:=M) hν hg he hs=fieldGraph (n:=n) (M:=M) hν hg he hs := by
  rw [←drive_graph_eq]
  exact funext fun u => (reference_graph_integral hν hg he hs u).2

theorem reference_graph_difference (u : ℝ) :
    referenceGraph (n:=n) (M:=M) hν hg he hs u-remainingGraph (n:=n) (M:=M) hν hg he hs u=
      orderedGraph U ε u := by
  rw [reference_graph_eq,field_graph_difference]

theorem reference_middle_difference {z a b : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    graphAverage (referenceGraph (n:=n) (M:=M) hν hg he hs) z a b-
      graphAverage (remainingGraph (n:=n) (M:=M) hν hg he hs) z a b=orderedMiddle U ε z a b := by
  rw [reference_graph_eq]
  exact field_middle_difference hν hg he hs ha hab hz

theorem reference_cross_vanishes {ν δ B A α ℓ : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B)
    (ha : 0≤A) (hα : 0<α) (hℓ : 0<ℓ)
    {ι : Type*} {l : Filter ι} (n M : ι → ℕ) [∀ i, NeZero (M i)] (ε : ι → ℝ)
    (hn : Tendsto n l atTop) (aspect : ∀ᶠ i in l, (n i:ℝ)≤A*M i)
    (pos : ∀ᶠ i in l, 0≤ε i) (scale : Tendsto (fun i => ε i ^ 2*n i) l (𝓝 ℓ))
    {η : ℝ} (tol : 0<η) :
    ∀ᶠ i in l, ∃ (hε : 0≤ε i) (hs : 3*ε i<ν^4),
      let z := α*ε i ^ 2
      let a := z*δ*n i
      let b := z*B*n i
      let g := referenceGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      let r := remainingGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      IntervalIntegrable (fun y => middleWeight y*graphRecord g (y/z)) volume a b ∧
      IntervalIntegrable (fun y => middleWeight y*graphRecord r (y/z)) volume a b ∧
      |graphAverage g z a b-graphAverage r z a b|<η := by
  filter_upwards [field_cross_vanishes hν hd hb ha hα hℓ n M ε hn aspect pos scale tol] with i h
  obtain ⟨e,s,k⟩ := h
  refine ⟨e,s,?_⟩
  simp only [reference_graph_eq]
  exact k


end
end SlabHeat3D
