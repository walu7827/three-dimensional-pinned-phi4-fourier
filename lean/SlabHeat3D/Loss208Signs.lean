import SlabHeat3D.Loss208Time
import SlabHeat3D.BareCollisionWidth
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
variable {f : SlabWave → ℂ}

abbrev Signs208 := Bool × Bool × Bool

def signs208 (s : Signs208) : FourSigns := ![true,s.1,s.2.1,s.2.2]

def weight208 (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :=
  f k.1 / ((bareFrequency ν (0,k.2.1):ℂ)^2*(bareFrequency ν (0,k.2.2):ℂ)^2*
    (bareFrequency ν (0,lastWave k):ℂ)^2)

def width208 (ν : ℝ) (f : SlabWave → ℂ) (u : ℝ) (s : Signs208) :=
  ∫ k,(resonanceKernel u (wavePhase ν 0 k (signs208 s)):ℂ)*weight208 ν f k ∂freeLaw

include p in
theorem weight_cont208 (c : Continuous f) : Continuous (weight208 ν f) := by
  have w : Continuous (fun k => (ω k:ℂ)) :=
    Complex.continuous_ofReal.comp ((dispersion_cont ν).comp (continuous_const.prodMk continuous_id))
  have b (k) : (ω k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'
  exact (c.comp continuous_fst).div
    ((((w.comp continuous_snd.fst).pow 2).mul ((w.comp continuous_snd.snd).pow 2)).mul
      ((w.comp last_wave_cont).pow 2)) (fun k =>
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (b _)) (pow_ne_zero _ (b _))) (pow_ne_zero _ (b _)))

private theorem eight208 (a b c d : ℝ) :
    (∑ s : Signs208,Real.cos (a+waveSign s.1*b+waveSign s.2.1*c+waveSign s.2.2*d))=
      8*Real.cos a*Real.cos b*Real.cos c*Real.cos d := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,waveSign,if_true,Bool.false_eq_true,
    if_false,one_mul,neg_one_mul,Real.cos_add,Real.sin_add,Real.cos_neg,Real.sin_neg]
  ring

include p in
theorem expand208 (f : SlabWave → ℂ) (t : ℝ) (k : FreeWaves) :
    (f k.1*(Real.cos (t*ω k.1):ℂ))*link205 ν t (0,k.2.1)*link205 ν t (0,k.2.2)*
      link205 ν t (0,lastWave k)=
      (1/8:ℂ)*∑ s : Signs208,(Real.cos (t*wavePhase ν 0 k (signs208 s)):ℂ)*weight208 ν f k := by
  have e (s : Signs208) : t*wavePhase ν 0 k (signs208 s)=
      t*ω k.1+waveSign s.1*(t*ω k.2.1)+waveSign s.2.1*(t*ω k.2.2)+
        waveSign s.2.2*(t*ω (lastWave k)) := by
    simp [wavePhase,Fin.sum_univ_four,signs208,closedWaves,show waveSign true=1 from rfl]
    ring
  simp_rw [e]
  rw [←sum_mul,←Complex.ofReal_sum,eight208]
  simp only [link_cos205 p,weight208,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_inv]
  ring

end
end SlabHeat3D.EulerSum
