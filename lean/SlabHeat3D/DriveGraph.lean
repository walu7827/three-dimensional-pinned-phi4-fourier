import SlabHeat3D.DriveTracks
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

def pathGraph (u : ℝ) (w : DriveSample n M) :=
  pairedGraph U ε (driveKernel hν hg he hs w) u

def driveGraph (u : ℝ) := ∫ w, pathGraph (n:=n) (M:=M) hν hg he hs u w ∂driveLaw n M

theorem drive_track_exchange (v : PairIndex n M) (u : ℝ) :
    Integrable (fun w => ∫ p in trackDomain u, driveTerm hν hg he hs v u p w) (driveLaw n M) ∧
    (∫ w, (∫ p in trackDomain u, driveTerm hν hg he hs v u p w) ∂driveLaw n M)=
      ∫ p in trackDomain u, pairedTerm U (fieldKernel hν hg he hs) v (u,p) := by
  have h := drive_term_integrable hν hg he hs v u
  refine ⟨h.integral_prod_right,?_⟩
  rw [←integral_integral_swap h]
  exact integral_congr_ae ((ae_restrict_mem (track_measurable u)).mono
    fun _ hp => (drive_term_moment hν hg he hs v u hp).2)

theorem path_graph_integrable (u : ℝ) :
    Integrable (pathGraph (n:=n) (M:=M) hν hg he hs u) (driveLaw n M) :=
  (integrable_finset_sum Finset.univ (fun v _ =>
    (drive_track_exchange hν hg he hs v u).1)).const_mul _

theorem drive_graph_eq :
    driveGraph (n:=n) (M:=M) hν hg he hs=fieldGraph (n:=n) (M:=M) hν hg he hs := by
  funext u
  change (∫ w, ((3*ε)^2)^2/(2*(M:ℝ)^2) * ∑ v : PairIndex n M,
    (∫ p in trackDomain u, driveTerm hν hg he hs v u p w) ∂driveLaw n M)=_
  rw [integral_const_mul,integral_finset_sum _ (fun v _ => (drive_track_exchange hν hg he hs v u).1)]
  simp_rw [fun v : PairIndex n M => (drive_track_exchange hν hg he hs v u).2]
  rfl

theorem drive_middle_difference {z a b : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    graphAverage (driveGraph (n:=n) (M:=M) hν hg he hs) z a b-
      graphAverage (remainingGraph (n:=n) (M:=M) hν hg he hs) z a b=orderedMiddle U ε z a b := by
  rw [drive_graph_eq]
  exact field_middle_difference hν hg he hs ha hab hz

/-- The full path integral and the five retained contractions differ by a vanishing term. -/
theorem drive_cross_vanishes {ν δ B A α ℓ : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B)
    (ha : 0≤A) (hα : 0<α) (hℓ : 0<ℓ)
    {ι : Type*} {l : Filter ι} (n M : ι → ℕ) [∀ i, NeZero (M i)] (ε : ι → ℝ)
    (hn : Tendsto n l atTop) (aspect : ∀ᶠ i in l, (n i:ℝ)≤A*M i)
    (pos : ∀ᶠ i in l, 0≤ε i) (scale : Tendsto (fun i => ε i ^ 2*n i) l (𝓝 ℓ))
    {η : ℝ} (tol : 0<η) :
    ∀ᶠ i in l, ∃ (hε : 0≤ε i) (hs : 3*ε i<ν^4),
      let z := α*ε i ^ 2
      let a := z*δ*n i
      let b := z*B*n i
      let g := driveGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      let r := remainingGraph (n := n i) (M := M i) hν (by norm_num : (0:ℝ)≤1) hε hs
      IntervalIntegrable (fun y => middleWeight y*graphRecord g (y/z)) volume a b ∧
      IntervalIntegrable (fun y => middleWeight y*graphRecord r (y/z)) volume a b ∧
      |graphAverage g z a b-graphAverage r z a b|<η := by
  filter_upwards [field_cross_vanishes hν hd hb ha hα hℓ n M ε hn aspect pos scale tol] with i h
  obtain ⟨e,s,k⟩ := h
  refine ⟨e,s,?_⟩
  simp only [drive_graph_eq]
  exact k


end
end SlabHeat3D
