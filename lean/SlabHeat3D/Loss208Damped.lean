import SlabHeat3D.Loss208Signs
import SlabHeat3D.Loss208Cube
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "μ₀" => volume.restrict (Ioi (0:ℝ))
variable {f : SlabWave → ℂ}

def damp208 (ν u : ℝ) (k : SlabWave) :=
  3*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*oscillation208 ν t k)

include p in
theorem damp_test208 (c : Continuous f) {u : ℝ} (hu : 0<u) :
    Integrable (fun k => f k*damp208 ν u k) waveLaw ∧
    (∫ k,f k*damp208 ν u k ∂waveLaw)=
      3*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*(∫ k,f k*oscillation208 ν t k ∂waveLaw)) := by
  obtain ⟨b,i,h⟩ := majorant208 p
  let F := fun t k => (Real.exp (-u*t):ℂ)*(f k*oscillation208 ν t k)
  have a : Continuous (Function.uncurry F) :=
    (show Continuous (fun z : ℝ × SlabWave => (Real.exp (-u*z.1):ℂ)) by fun_prop).mul
      ((c.comp continuous_snd).mul (oscillation_cont208 p))
  have j := c.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have v : Integrable (Function.uncurry F) ((μ₀).prod waveLaw) := by
    refine (i.mul_prod j.norm).mono' a.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))] with z hz
    simp only [Function.uncurry,F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hz.le))).trans ?_
    rw [mul_comm ‖f _‖]
    exact mul_le_mul_of_nonneg_right (h _ hz _).2 (norm_nonneg _)
  have e : (fun k => f k*damp208 ν u k)=fun k => 3*(∫ t,F t k ∂μ₀) := by
    funext k
    simp only [damp208,F,←integral_const_mul]
    congr 1
    funext t
    ring
  rw [e,integral_const_mul,←integral_integral_swap v]
  refine ⟨v.integral_prod_right.const_mul _,?_⟩
  simp only [F,integral_const_mul]

include p in
/-- Positive width. Each of the eight phases has weight 1/8. -/
theorem eight_width208 (c : Continuous f) {u : ℝ} (hu : 0<u) :
    (∫ k,f k*damp208 ν u k ∂waveLaw)=(3/8:ℂ)*∑ s,width208 ν f u s := by
  let A := weight208 ν f
  let φ := fun s k => wavePhase ν 0 k (signs208 s)
  let g := fun s (t : ℝ) k => (Real.cos (t*φ s k):ℂ)*A k
  have a := weight_cont208 p c
  have i := a.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  have e (t : ℝ) : (∫ k,f k*oscillation208 ν t k ∂waveLaw)=
      (1/8:ℂ)*∑ s,∫ k,g s t k ∂freeLaw := by
    have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
    have q := cube_test208 p (f:=fun k => f k*(Real.cos (t*ω k):ℂ)) (c.mul (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp ((continuous_const (y:=t)).mul w)))) t
    simp only [oscillation208,←mul_assoc]
    rw [q]
    simp_rw [expand208 p]
    rw [integral_const_mul,integral_finset_sum]
    · intro s _
      exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (wave_phase_cont ν 0 (signs208 s))))).mul a).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [(damp_test208 p c hu).2]
  simp_rw [e,mul_left_comm (Complex.ofReal _) (1/8:ℂ),Finset.mul_sum _ _ (Complex.ofReal _)]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ =>
    damped_average_integrable i (wave_phase_cont ν 0 (signs208 s)) hu)]
  have z (s) := damped_average_eq i (wave_phase_cont ν 0 (signs208 s)) hu
  simp only [z,width208]
  ring

end
end SlabHeat3D.EulerSum
