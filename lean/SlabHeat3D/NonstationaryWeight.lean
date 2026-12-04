import SlabHeat3D.StationaryDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set Filter

def regularSlope (d : RealTriple) (p : AngularPoint) : Prop :=
  0<p.1.1 ∧ first p.1.1 p.1.2 p.2 d≠0

def divideSlope (d : RealTriple) (a : AngularPoint → ℂ) (p : AngularPoint) :=
  a p/(first p.1.1 p.1.2 p.2 d : ℂ)

def slopeD (d : RealTriple) (a : AngularPoint → ℂ) (p : AngularPoint) :=
  fderiv ℝ (divideSlope d a) p (0,d)

structure AwaySlope (d : RealTriple) (a : AngularPoint → ℂ) : Prop where
  compact : HasCompactSupport a
  regular : ∀ p ∈ tsupport a, regularSlope d p

variable {a : AngularPoint → ℂ} {d : RealTriple}

theorem divide_support : tsupport (divideSlope d a) ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra k
  exact hp (by simp [divideSlope,image_eq_zero_of_notMem_tsupport k])

theorem AwaySlope.next (h : AwaySlope d a) : AwaySlope d (slopeD d a) := by
  have sub : tsupport (slopeD d a) ⊆ tsupport a := by
    apply Subset.trans _ (divide_support (d := d))
    apply closure_minimal _ (isClosed_tsupport _)
    intro p hp
    by_contra k
    exact hp (by rw [slopeD,fderiv_of_notMem_tsupport ℝ k]; rfl)
  exact ⟨IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) sub,
    fun p hp => h.regular p (sub hp)⟩

theorem AwaySlope.smooth (h : AwaySlope d a) {n : WithTop ℕ∞} (s : ContDiff ℝ n a) :
    ContDiff ℝ n (divideSlope d a) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases k : p ∈ tsupport a
  · obtain ⟨m,f⟩ := h.regular p k
    have c := ((joint_first m d).of_le (show n≤⊤ from le_top)).inv f
    unfold divideSlope
    simp only [div_eq_mul_inv,←Complex.ofReal_inv]
    exact s.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p c)
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun x => k (divide_support x)))

theorem AwaySlope.smooth_next (h : AwaySlope d a) {n l : WithTop ℕ∞}
    (s : ContDiff ℝ n a) (le : l+1≤n) : ContDiff ℝ l (slopeD d a) :=
  ((h.smooth s).fderiv_right le).clm_apply contDiff_const

theorem compact_angle_integrable (h : HasCompactSupport a) (s : Continuous a)
    (u : Control) (t : ℝ) : Integrable (angleWave u t a) := by
  have i : Isometry (fun r : RealTriple => (u,r)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Prod.dist_eq,dist_nonneg]
  exact (angle_wave_cont s u t).integrable_of_hasCompactSupport
    (h.comp_isClosedEmbedding i.isClosedEmbedding).mul_left

theorem compact_angle_bound (h : HasCompactSupport a) (s : Continuous a) :
    ∃ C : ℝ, 0<C ∧ ∀ u t, ‖∫ y, angleWave u t a y‖≤C := by
  let D := Prod.snd '' tsupport a
  have cp : IsCompact D := IsCompact.image h continuous_snd
  obtain ⟨B,k⟩ := h.exists_bound_of_continuous s
  refine ⟨1+|B| * volume.real D,by positivity,?_⟩
  intro u t
  have out (y) (hy : y ∉ D) : angleWave u t a y=0 := by
    have z : (u,y) ∉ tsupport a := fun m => hy ⟨(u,y),m,rfl⟩
    simp [angleWave,image_eq_zero_of_notMem_tsupport z]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply norm_setIntegral_le_of_norm_le_const cp.measure_lt_top
  intro y _
  rw [angleWave,norm_mul,carrier_unit,one_mul]
  exact (k _).trans (le_abs_self _)
end Dispersion

end
end SlabHeat3D
