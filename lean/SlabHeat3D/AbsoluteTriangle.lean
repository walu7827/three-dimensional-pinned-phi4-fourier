import SlabHeat3D.OrderedWindow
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

theorem positive_interval_control {a b : ℝ} (h : a≤b) {f g : ℝ → ℝ}
    (c : Continuous g) (m : ∀ t ∈ Icc a b, 0≤f t ∧ f t≤g t) :
    0≤(∫ t in a..b, f t) ∧ (∫ t in a..b, f t)≤∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
  have p := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
    (fun t (ht : t ∈ Ioc a b) => m t ⟨ht.1.le,ht.2⟩)
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp (c.intervalIntegrable a b (μ := volume))
  exact ⟨integral_nonneg_of_ae (p.mono fun _ k => k.1),
    integral_mono_of_nonneg (p.mono fun _ k => k.1) i (p.mono fun _ k => k.2)⟩

theorem positive_triangle_control (ν : ℝ) (V : VType) {L : ℝ} (hl : 0≤L)
    (f : ℝ → ℝ → ℝ → ℝ)
    (m : ∀ x y d, x≤d → d≤y → 0≤f x y d ∧ f x y d≤crossMajorant ν V x y) :
    (∫ x in -L..L, ∫ y in x..L, ∫ d in x..y, f x y d)≤
      (((n:ℝ)+1)*(M:ℝ)^2)/(4*ν^4)*bubbleTriangle (slabBubble V) L := by
  have c := bubble_continuous V
  have b := upper_continuous L (F := fun x y => (y-x)*crossMajorant ν V x y)
    (by unfold Function.uncurry crossMajorant; fun_prop)
  apply le_trans (b := ∫ x in -L..L, ∫ y in x..L, (y-x)*crossMajorant ν V x y)
  · refine (positive_interval_control (neg_le_self hl) b ?_).2
    intro x hx
    apply positive_interval_control hx.2 (by unfold crossMajorant; fun_prop)
    intro y hy
    have k := positive_interval_control hy.1 (f := f x y)
      (continuous_const (y := crossMajorant ν V x y)) (fun d hd => m x y d hd.1 hd.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using k
  · apply le_of_eq
    unfold bubbleTriangle upperIntegral
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    unfold crossMajorant
    ring

theorem lag_box_measurable (L : ℝ) : MeasurableSet (lagBox L) := by
  unfold lagBox
  simp only [Set.mem_Ioo,Set.mem_prod,Set.mem_Ioi,setOf_and]
  measurability

theorem clipped_density (V : VType) {T : ℝ} (ht : 0<T) (L : ℝ) :
    lagDensity V T L=(lagBox L).indicator (orderDensity V T ∘ fromLag) := by
  funext p
  by_cases h : p ∈ lagBox L
  · have k : p ∈ lagBox (max T L) :=
      ⟨⟨lt_of_le_of_lt (neg_le_neg (le_max_right T L)) h.1.1,
        h.1.2.trans_le (le_max_right T L)⟩,
        ⟨h.2.1.1,h.2.1.2.trans_le (le_max_right T L)⟩,h.2.2⟩
    rw [indicator_of_mem h,clock_pullback V ht (le_max_left T L)]
    unfold lagDensity
    rw [indicator_of_mem h,indicator_of_mem k]
  · simp only [lagDensity,indicator_of_notMem h]

theorem clipped_integrable (V : VType) {T : ℝ} (ht : 0<T) (L : ℝ) :
    Integrable (lagDensity V T L) volume := by
  rw [clipped_density V ht]
  exact (clock_preserving.integrable_comp_of_integrable
    (order_density_integrable V T)).indicator (lag_box_measurable L)

theorem lag_norm_change (V : VType) {T L : ℝ} (ht : 0<T) (hl : 0≤L) :
    (∫ p, ‖lagDensity V T L p‖)=
      ∫ x in -L..L, ∫ y in x..L, ∫ d in x..y,
        ∫ z, ‖windowDensity V signedPorts T x y d z‖ ∂outerTimes := by
  let f := fun p : FiveTimes => ‖windowDensity V signedPorts T p.1 p.2.1 p.2.2.1 p.2.2.2‖
  have eq : (fun p => ‖lagDensity V T L p‖)=(lagBox L).indicator f := by
    funext p
    by_cases h : p ∈ lagBox L <;> simp [lagDensity,f,h]
  rw [eq]
  apply box_integral f hl
  rw [←eq]
  exact (clipped_integrable V ht L).norm

end
end SlabHeat3D
