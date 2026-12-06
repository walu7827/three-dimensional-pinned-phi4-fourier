import SlabHeat3D.CornerCover
import SlabHeat3D.LocalScalarDispersion
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter
open scoped ContDiff

def weightedKernel (a : AngularPoint → ℂ) (m t : ℝ) (k : FrequencyTriple) :=
  tripleAverage (angleWave (m,speed k t) t a)

theorem kernel_partition {P : AngularPoint → ℂ} (h : AngularPiece P)
    (m : ℝ) {t : ℝ} (ht : 0<t) (k : FrequencyTriple) :
    scalarKernel m (-1) t k-weightedKernel (fun x => 1-P x) m t k=
      angleFactor*(∫ y, angleWave (m,speed k t) t P y) := by
  let u : Control := (m,speed k t)
  let f := fun x => angleWave u t (fun _ => 1) x
  let g := angleWave u t (fun x => 1-P x)
  have cf : Continuous f := angle_wave_cont continuous_const _ _
  have cg : Continuous g := angle_wave_cont (continuous_const.sub h.smooth.continuous) _ _
  have eq : scalarKernel m (-1) t k=tripleAverage f := by
    rw [kernel_phase _ _ ht.ne']
    simp only [f,angleWave,mul_one]
    rfl
  have e : angleWave u t P=fun y => f y-g y := by
    funext y
    simp only [f,g,angleWave]
    ring
  rw [eq,←supported_average h.smooth.continuous h.inside]
  change tripleAverage f-tripleAverage g=tripleAverage (angleWave u t P)
  rw [e,triple_cube cf,triple_cube cg,triple_cube (cf.sub cg),
    integral_sub (cf.continuousOn.integrableOn_compact angle_cube_compact)
      (cg.continuousOn.integrableOn_compact angle_cube_compact),mul_sub]

theorem weight_time {t : ℝ} (ht : 1≤t) :
    dispersionWeight t*t^(-((7:ℝ)/6))≤(2:ℝ)^((7:ℝ)/6) := by
  have p : 0<t := by linarith
  have k : dispersionWeight t≤(2*t)^((7:ℝ)/6) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) p.le] at k
  rw [Real.rpow_neg p.le,←div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr k

theorem AngularPiece.kernel_bound {P : AngularPoint → ℂ} (h : AngularPiece P) :
    ∃ K : ℝ, 0<K ∧ ∀ m t : ℝ, 1≤t → ∀ k,
      dispersionWeight t*‖scalarKernel m (-1) t k-weightedKernel (fun x => 1-P x) m t k‖≤K := by
  obtain ⟨C,hc,b⟩ := h.decay
  refine ⟨1+‖angleFactor‖*C*(2:ℝ)^((7:ℝ)/6),by positivity,?_⟩
  intro m t ht k
  have pos : 0<t := by linarith
  rw [kernel_partition h m pos k,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (b (m,speed k t) t pos).2 (norm_nonneg _))
    (dispersion_weight_pos pos.le).le).trans
  have q := mul_le_mul_of_nonneg_left (weight_time ht) (by positivity : 0≤‖angleFactor‖*C)
  linarith only [q]

/-- The surviving amplitude agrees with the original constant near
every face and vanishes on a joint neighborhood of every bad corner. -/
structure OffCorners (a d : ℝ) (w : AngularPoint → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact_change : HasCompactSupport (fun x => 1-w x)
  interior_change : ∀ p ∈ tsupport (fun x => 1-w x), p.2 ∈ openAngles
  away : ∀ p ∈ cornerSet a d, p ∉ tsupport w

theorem remove_corners {a d : ℝ} (ha : 0<a) :
    ∃ w K, OffCorners a d w ∧ 0<K ∧ ∀ m t : ℝ, 1≤t → ∀ k,
      dispersionWeight t*‖scalarKernel m (-1) t k-weightedKernel w m t k‖≤K := by
  obtain ⟨P,h,one⟩ := cover_corners (d := d) ha
  obtain ⟨K,hk,b⟩ := h.kernel_bound
  have eq : (fun x => 1-(1-P x))=P := by funext x; ring
  refine ⟨fun x => 1-P x,K,⟨contDiff_const.sub h.smooth,by rw [eq]; exact h.compact,
    by rw [eq]; exact h.inside,?_⟩,hk,b⟩
  intro p hp
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [one p hp] with x hx
  exact sub_eq_zero.mpr (show P x=1 from hx).symm

end Dispersion

end
end SlabHeat3D
