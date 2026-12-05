import SlabHeat3D.FaceAngularInversion
import SlabHeat3D.ReferenceSimplex
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

private theorem scaled_tent {n : ℕ} (hn : 0<n) {h L : ℝ} (hp : 0<h) (hl : h≤L)
    (z : ℝ) (f : ℝ → ℂ) :
    (∫ t in 0..L*n,(((z*n)^2*Real.exp (-(z*n)*h)*max 0 (h-t/n):ℝ):ℂ)*f t)=
      (n:ℂ)*((recordWeight z (h*n):ℂ)*tentReading f (h*n)) := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have a := mul_nonneg hp.le p.le
  have b : h*n≤L*n := mul_le_mul_of_nonneg_right hl p.le
  rw [intervalIntegral.integral_of_le (a.trans b),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl b) (by
        intro t ht
        have q : h≤t/n := (le_div_iff₀ p).mpr (le_of_not_ge fun r => ht.2 ⟨ht.1.1,r⟩)
        simp [max_eq_left (sub_nonpos.mpr q)]),
    ←intervalIntegral.integral_of_le a,tentReading,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le a] at ht
  have q := (div_le_iff₀ p).mpr ht.2
  dsimp only
  rw [max_eq_right (sub_nonneg.mpr q),recordWeight,show -(z*n)*h= -z*(h*n) by ring]
  push_cast
  have u : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have v : (h:ℂ)≠0 := by exact_mod_cast hp.ne'
  field_simp

/-- Undo the common clock in R11 (88) to recover exactly the original
R1 record endpoints zδn and zLn. -/
theorem face_middle_clock {n : ℕ} (hn : 0<n) {z δ L : ℝ} (hz : 0<z)
    (hd : 0<δ) (hl : δ≤L) {f : ℝ → ℂ} (cf : ContinuousOn f (Ici 0)) :
    middleReading z (δ*n) (L*n) f=∫ t in Ioi 0,faceRecordClock n z δ L (t/n)*f t := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have a := mul_nonneg (hd.le.trans hl) p.le
  let g := fun h t : ℝ => (((z*n)^2*Real.exp (-(z*n)*h)*max 0 (h-t/n):ℝ):ℂ)*f t
  have c : ContinuousOn (Function.uncurry g) (Icc δ L ×ˢ Icc 0 (L*n)) := by
    unfold Function.uncurry g
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      fun_prop
    · exact cf.comp continuous_snd.continuousOn (fun _ h => h.2.1)
  rw [extend_source_clock (T:=L*n) measurableSet_Ioi Ioc_subset_Ioi_self (Subset.refl _)
    (fun t ht => by rw [face_record_clock_stop n z hl ((le_div_iff₀ p).mpr ht),zero_mul]),
    ←intervalIntegral.integral_of_le a,middle_reading_time hz]
  have e (t) : faceRecordClock n z δ L (t/n)*f t=∫ h in δ..L,g h t :=
    (intervalIntegral.integral_mul_const _ _).symm
  simp_rw [e]
  rw [←(Dispersion.closed_rectangle_fubini hl a c).2]
  let r := fun t => (recordWeight z t:ℂ)*tentReading f t
  have q := intervalIntegral.integral_comp_mul_right (a:=δ) (b:=L) r p.ne'
  have u : (∫ t in δ*n..L*n,r t)=(n:ℝ) • (∫ h in δ..L,r (h*n)) := by
    rw [q,smul_inv_smul₀ p.ne']
  rw [u,Complex.real_smul,←intervalIntegral.integral_const_mul]
  push_cast
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hl] at hh
  exact (scaled_tent hn (hd.trans_le hh.1) hh.2 z f).symm

end
end SlabHeat3D
