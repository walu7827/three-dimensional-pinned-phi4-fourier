import SlabHeat3D.RetainedWindow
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

def weightedHeat (n M : ℕ) [NeZero M] (ν g ε z y : ℝ) :=
  middleWeight y*heatRate n M ν g ε (y/z)

def retainedHeat (z y : ℝ) :=
  middleWeight y*(1/2-graphRecord (retainedCurve (n:=n) (M:=M) hν hg he hs) (y/z))

local notation "K₀" => retainedCurve (n:=n) (M:=M) hν hg he hs
local notation "W₀" => weightedHeat n M ν g ε
local notation "L₀" => retainedHeat (n:=n) (M:=M) hν hg he hs

theorem heat_middle_split (hn : 0<n) {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    IntervalIntegrable (W₀ z) volume a b ∧ IntervalIntegrable (L₀ z) volume a b ∧
    (∫ y in a..b, W₀ z y)-(∫ y in a..b, L₀ z y)=
      -(graphAverage R₀ z a b-graphAverage G₀ z a b) := by
  let f := fun y => middleWeight y*graphRecord (fun s => R₀ s-G₀ s) (y/z)
  have i : IntervalIntegrable f volume a b :=
    graph_average_integrable (reference_difference_cont hν hg he hs) ha hab hz
  have j : IntervalIntegrable (L₀ z) volume a b := by
    have c : Continuous (fun y => middleWeight y*(1/2)) := by unfold middleWeight; fun_prop
    unfold retainedHeat
    simp_rw [mul_sub]
    exact (c.intervalIntegrable _ _).sub (graph_average_integrable (retained_cont hν hg he hs hn) ha hab hz)
  have e : EqOn (W₀ z) (fun y => L₀ z y-f y) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro y hy
    have k := heat_cross_record (M:=M) hν hg he hs hn (div_pos (ha.trans_le hy.1) hz)
    dsimp only [weightedHeat,retainedHeat,f]
    rw [←mul_sub]
    congr 1
    linarith
  have c : Continuous R₀ := by rw [reference_graph_eq]; exact field_graph_continuous hν hg he hs
  refine ⟨(intervalIntegrable_congr (e.mono uIoc_subset_uIcc)).mpr (j.sub i),j,?_⟩
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_sub j i,
    graph_average_sub c (remaining_graph_continuous hν hg he hs) ha hab hz]
  unfold graphAverage
  dsimp only [f]
  ring

theorem heat_middle_cross (hn : 0<n) {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    (∫ y in a..b, W₀ z y)-(∫ y in a..b, L₀ z y)= -orderedMiddle U ε z a b := by
  rw [(heat_middle_split hν hg he hs hn ha hab hz).2.2,reference_middle_difference hν hg he hs ha hab hz]

/-- Removal inside the measured response, keeping all other terms at their actual values. -/
theorem heat_cross_vanishes {ν δ B A α ℓ : ℝ} (hν : 0<ν) (hd : 0<δ) (hb : δ≤B)
    (ha : 0≤A) (hα : 0<α) (hℓ : 0<ℓ)
    {ι : Type*} {l : Filter ι} (n M : ι → ℕ) [∀ i, NeZero (M i)] (ε : ι → ℝ)
    (hn : Tendsto n l atTop) (aspect : ∀ᶠ i in l, (n i:ℝ)≤A*M i)
    (pos : ∀ᶠ i in l, 0≤ε i) (scale : Tendsto (fun i => ε i ^ 2*n i) l (𝓝 ℓ))
    {η : ℝ} (tol : 0<η) :
    ∀ᶠ i in l, ∃ (hε : 0≤ε i) (hs : 3*ε i<ν^4),
      let z := α*ε i ^ 2
      let a := z*δ*n i
      let b := z*B*n i
      let w := weightedHeat (n i) (M i) ν 1 (ε i) z
      let r := retainedHeat (n:=n i) (M:=M i) hν (by norm_num : (0:ℝ)≤1) hε hs z
      IntervalIntegrable w volume a b ∧ IntervalIntegrable r volume a b ∧
      |(∫ y in a..b, w y)-(∫ y in a..b, r y)|<η := by
  filter_upwards [reference_cross_vanishes hν hd hb ha hα hℓ n M ε hn aspect pos scale tol,
    hn.eventually (eventually_gt_atTop 0),scale.eventually (lt_mem_nhds hℓ)] with i h hn' hpos
  obtain ⟨e,s,_,_,k⟩ := h
  refine ⟨e,s,?_⟩
  have p : 0<ε i ^ 2 := pos_of_mul_pos_left hpos (by positivity)
  have z := mul_pos hα p
  have a := mul_pos (mul_pos z hd) (show 0<(n i:ℝ) by exact_mod_cast hn')
  have ab := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb z.le) (Nat.cast_nonneg (α:=ℝ) (n i))
  obtain ⟨u,v,t⟩ := heat_middle_split (M:=M i) hν (by norm_num : (0:ℝ)≤1) e s hn' a ab z
  exact ⟨u,v,by rw [t,abs_neg]; exact k⟩


end
end SlabHeat3D
