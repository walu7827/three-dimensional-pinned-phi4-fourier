import SlabHeat3D.LagProcess
import SlabHeat3D.GaussianCoordinates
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
local notation "P" => LagPoint n M

theorem sample_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {σ : Measure β} {p : α → β} (m : MeasurePreserving p ρ σ)
    {f : β → ℝ} (i : Integrable f σ) :
    Integrable (fun x => f (p x)) ρ ∧ (∫ x, f (p x) ∂ρ)=∫ y, f y ∂σ := by
  refine ⟨m.integrable_comp_of_integrable i,?_⟩
  have a : AEStronglyMeasurable f (ρ.map p) := m.map_eq.symm ▸ i.aestronglyMeasurable
  have e := integral_map m.measurable.aemeasurable a
  rw [m.map_eq] at e
  exact e.symm

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg hε hs
local notation "C₀" => hartreeProfile n M hν hg hε hs

theorem field_mean (a : P) :
    Integrable (fun x => x a) Λ ∧ (∫ x, x a ∂Λ)=0 := by
  let s : Finset P := {a}
  let i : s := ⟨a,by simp [s]⟩
  let G := coordinateFamily (lagBlock U s)
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  obtain ⟨j,e⟩ := sample_integral (lag_sample_map hν hg hε hs s) (G.law L).integrable
  exact ⟨j,e.trans (G.mean L)⟩

theorem field_pair (a b : P) :
    Integrable (fun x => x a*x b) Λ ∧ (∫ x, x a*x b ∂Λ)=lagKernel U a b := by
  let s : Finset P := {a,b}
  let i : s := ⟨a,by simp [s]⟩
  let j : s := ⟨b,by simp [s]⟩
  let G := coordinateFamily (lagBlock U s)
  let L := fun k : s => EuclideanSpace.proj (𝕜 := ℝ) k
  obtain ⟨p,e⟩ := sample_integral (lag_sample_map hν hg hε hs s)
    (((G.powers (L i)).mul (G.powers (L j))).integrable)
  exact ⟨p,e.trans (coordinate_pair (block_positive hν hg hε hs s) i j)⟩

theorem field_four (a b c d : P) :
    let f := centeredFour (fun p : P => C₀ p.2) a b c d
    Integrable f Λ ∧ (∫ x, f x ∂Λ)=fourCovariances (lagKernel U) a b c d := by
  let s : Finset P := {a,b,c,d}
  let i : s := ⟨a,by simp [s]⟩
  let j : s := ⟨b,by simp [s]⟩
  let k : s := ⟨c,by simp [s]⟩
  let l : s := ⟨d,by simp [s]⟩
  obtain ⟨p,e⟩ := coordinate_four (block_positive hν hg hε hs s) i j k l
  obtain ⟨q,r⟩ := sample_integral (lag_sample_map hν hg hε hs s) p
  have v (o : s) : lagBlock U s o o=C₀ o.val.2 := by
    change lagCov U (o.val.1-o.val.1) _ _=_
    rw [sub_self,lag_diagonal hν hg hε hs]
  have w := r.trans e
  simp only [v] at q w
  exact ⟨q,w⟩


end
end SlabHeat3D
