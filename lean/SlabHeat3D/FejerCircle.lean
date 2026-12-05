import SlabHeat3D.FrameTorus
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- R6 (51). The order n mean uses n+1 consecutive characters. -/
def fejerWave (n : ℕ) (x y : WaveCircle) :=
  ∑ r : Fin (n+1),fourier (r.val:ℤ) x*conj (fourier (r.val:ℤ) y)

def fejerKernel (n : ℕ) (x y : WaveCircle) := ‖fejerWave n x y‖^2/((n:ℝ)+1)

def chordSq (x y : WaveCircle) := ‖fourier 1 x-fourier 1 y‖^2

theorem fejer_nonneg (n : ℕ) (x y : WaveCircle) : 0≤fejerKernel n x y := by
  unfold fejerKernel
  positivity

@[fun_prop] theorem fejer_cont (n : ℕ) (x : WaveCircle) : Continuous (fejerKernel n x) := by
  unfold fejerKernel fejerWave
  fun_prop

@[fun_prop] theorem chord_sq_cont (x : WaveCircle) : Continuous (chordSq x) := by
  unfold chordSq
  fun_prop

theorem wave_unit (i : ℤ) (x : WaveCircle) : ‖fourier i x‖=1 := Circle.norm_coe _

/-- Multiplication by the first character difference telescopes the wave. -/
theorem fejer_chord (n : ℕ) (x y : WaveCircle) :
    fejerKernel n x y*chordSq x y≤4/((n:ℝ)+1) := by
  let z := fourier 1 x*conj (fourier 1 y)
  have u : ‖z‖=1 := by simp [z]
  have p (m : ℕ) : fourier (m:ℤ) x*conj (fourier (m:ℤ) y)=z^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,fourier_add,fourier_add,map_mul,pow_succ,←ih]
      unfold z
      ring
  have a : fejerWave n x y=∑ i ∈ Finset.range (n+1),z^i := by
    simp only [fejerWave,p]
    exact Fin.sum_univ_eq_sum_range _ _
  have b : ‖fourier 1 x-fourier 1 y‖=‖z-1‖ := by
    rw [show z-1=(fourier 1 x-fourier 1 y)*conj (fourier 1 y) by
          rw [sub_mul,Complex.mul_conj',wave_unit,Complex.ofReal_one,one_pow],
        norm_mul,Complex.norm_conj,wave_unit,mul_one]
  rw [fejerKernel,chordSq,a,b,div_mul_eq_mul_div,←mul_pow,←norm_mul,geom_sum_mul]
  have h := norm_sub_le (z^(n+1)) 1
  rw [norm_pow,u,one_pow,norm_one] at h
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (z^(n+1)-1)]) (by positivity)

/-- Normalized turns in the frame are the same probability law as the
normal angular coordinate, including the position variable modulo one. -/
theorem cell_wave_integral (f : WaveCircle → ℝ) :
    (∫ t,f (unitAngle t) ∂cellLaw)=∫ w,f w ∂waveHaar := by
  have h : 2*π≠0 := by positivity
  rw [cellLaw,integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    waveHaar,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage _ 0,zero_add]
  simpa only [mul_zero,mul_one,unitAngle] using
    intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) (fun t : ℝ => f (t:WaveCircle)) h

end
end SlabHeat3D
