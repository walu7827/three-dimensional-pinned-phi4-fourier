import SlabHeat3D.WindowMeasurable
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem window_integral {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {T x y d : ℝ} (ht : 0<T) (hx : x≤d) (hy : d≤y) :
    Integrable (windowDensity U W T x y d) outerTimes ∧
      (∫ z, ‖windowDensity U W T x y d z‖ ∂outerTimes)≤crossMajorant ν U x y := by
  let c := spanTime x y d
  have l : 0≤c-max d 0-(y-d) := sub_nonneg.mpr (le_sub_iff_add_le.mpr
    (by rw [add_comm]; exact le_max_left _ _))
  have k : 0≤c-max (-d) 0-(d-x) := sub_nonneg.mpr (le_sub_iff_add_le.mpr
    (by rw [add_comm]; exact le_max_right _ _))
  obtain ⟨i,_,b⟩ := slab_cross_integral hν hg hε hs w (sub_nonneg.mpr hy)
    (sub_nonneg.mpr hx) (le_max_right d 0) (le_max_right (-d) 0) l k x y 0
  let f := fun z : ℝ × ℝ => (recordTent T (z.1+c+z.2):ℂ)
  have m : Measurable f := by unfold f recordTent; fun_prop
  have p (z) : ‖f z‖≤1 := by
    obtain ⟨a,b'⟩ := tent_range ht (z.1+c+z.2)
    simpa [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a] using b'
  have j := i.bdd_mul m.aestronglyMeasurable (Filter.Eventually.of_forall p)
  refine ⟨j, (integral_mono j.norm i.norm ?_).trans b⟩
  intro z
  simp only [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (p z)

theorem segment_bound {W : BathPort M → BathPort M → ℂ} (w : PairBound W 1)
    {T x y : ℝ} (ht : 0<T) (h : x≤y) :
    IntervalIntegrable (windowBlock U W T x y) volume x y ∧
    ‖∫ d in x..y, windowBlock U W T x y d‖ ≤ (y-x)*crossMajorant ν U x y := by
  have m : Measurable (windowBlock U W T x y) :=
    block_measurable U W measurable_const measurable_const measurable_const measurable_id
  have i := interval_control h m (continuous_const (y := crossMajorant ν U x y))
    (fun _ hd => (norm_integral_le_integral_norm _).trans
      (window_integral hν hg hε hs w ht hd.1 hd.2).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using i


end
end SlabHeat3D
