import SlabHeat3D.LiftedAngles
import SlabHeat3D.CompactAngleDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

theorem harmonic_period (n : ℤ) : Function.Periodic (harmonic n) (2*π) := by
  intro x
  unfold harmonic
  push_cast
  rw [mul_add,add_mul,Complex.exp_add,mul_assoc (n:ℂ) (2*π:ℂ) I,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem lattice_periodic (m s t : ℝ) (k : FrequencyTriple) :
    PeriodicAngles (fun z => character3 k z*latticePhase m s t z) := by
  constructor <;> intro x y z <;>
    simp only [character3,latticePhase,latticeEnergy,Real.cos_add_two_pi,harmonic_period _ z]

theorem kernel_pointwise (m : ℝ) {t : ℝ} (ht : 0<t) (k : FrequencyTriple) (z : RealTriple) :
    character3 k z*latticePhase m (-1) t z=carrier t (phase m (speed k t) z) := by
  unfold character3 harmonic latticePhase carrier phase speed dot3 wave
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hn : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  field_simp
  ring

theorem kernel_lift (m : ℝ) {t : ℝ} (ht : 0<t) (k : FrequencyTriple) :
    scalarKernel m (-1) t k=angleFactor*
      (∫ z, carrier t (phase m (speed k t) z)*angleWindow3 z) := by
  have a := lift_average ((continuous_character3 k).mul (continuous_lattice_phase m (-1) t))
    (lattice_periodic m (-1) t k)
  simp only [Pi.mul_apply,kernel_pointwise m ht] at a
  exact a

theorem compact_velocity_decay {D : Set Control} (cp : IsCompact D)
    (pos : ∀ u ∈ D, 0<u.1) :
    ∃ C : ℝ, 0<C ∧ ∀ u ∈ D, ∀ t : ℝ, 0<t →
      ‖∫ z, carrier t (phase u.1 u.2 z)*angleWindow3 z‖≤C*t^(-((7:ℝ)/6)) := by
  obtain ⟨P,h,one⟩ := compact_decay_cut (cp.prod (show IsCompact (tsupport angleWindow3) from lift_compact))
    (fun p hp => pos _ hp.1)
  obtain ⟨C,k,b⟩ := h.decay (fun p => angleWindow3 p.2) (lift_smooth.comp contDiff_snd)
  refine ⟨C,k,?_⟩
  intro u hu t ht
  have eq (z) : angleWave u t (fun p => angleWindow3 p.2*P p) z=
      carrier t (phase u.1 u.2 z)*angleWindow3 z := by
    by_cases a : z ∈ tsupport angleWindow3
    · simp [angleWave,one (u,z) ⟨hu,a⟩]
    simp [angleWave,image_eq_zero_of_notMem_tsupport a]
  simpa only [eq] using (b u t ht).2

theorem bounded_kernel_decay {a b : ℝ} (ha : 0<a) (R : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ m ∈ Icc a b, ∀ t : ℝ, 1≤t → ∀ k,
      boundedVelocity R t k → dispersionWeight t*‖scalarKernel m (-1) t k‖≤K := by
  let V := Icc (-R) R
  let D := Icc a b ×ˢ V ×ˢ V ×ˢ V
  have cp : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C,p,h⟩ := compact_velocity_decay cp (fun _ hu => ha.trans_le hu.1.1)
  refine ⟨1+‖angleFactor‖*C*(2:ℝ)^((7:ℝ)/6),by positivity,?_⟩
  intro m hm t ht k hk
  have tp : 0<t := by linarith
  have v (x : ℝ) (hx : |x|≤R*t) : x/t ∈ V := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos tp]
    exact (div_le_iff₀ tp).mpr hx
  have mem : (m,speed k t) ∈ D := ⟨hm,v _ hk.1,v _ hk.2.1,v _ hk.2.2⟩
  rw [kernel_lift m tp,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ mem t tp)
    (norm_nonneg _)) (dispersion_weight_pos tp.le).le).trans
  have q := mul_le_mul_of_nonneg_left (weight_time ht) (by positivity : 0≤‖angleFactor‖*C)
  linarith only [q]
end Dispersion

end
end SlabHeat3D
