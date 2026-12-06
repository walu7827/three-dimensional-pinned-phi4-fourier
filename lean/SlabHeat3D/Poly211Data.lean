import SlabHeat3D.Poly211Reflect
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

def variables211 (ν : ℝ) (k : SlabWave) : RealTriple :=
  (bareFrequency ν (0,k)^2,(fourier 1 k.2.1).re,(fourier 1 k.2.2).re)

def real211 (ν : ℝ) (k : SlabWave) := (d206 ν k true).re

def imag211 (ν : ℝ) (k : SlabWave) :=
  (d206 ν k true).im/bareFrequency ν (0,k)

include p in
theorem data_cont211 : Continuous (variables211 ν) ∧ Continuous (real211 ν) ∧
    Continuous (imag211 ν) := by
  have c : Continuous (fun k => d206 ν k true) := by
    simp_rw [←diagonal_read206 p,diag206]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (continuous_finset_sum _ fun j _ => (symbol_cont205 p i j).mul continuous_const)
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  refine ⟨(w.pow 2).prodMk (Continuous.prodMk ?_ ?_),Complex.continuous_re.comp c,
    (Complex.continuous_im.comp c).div w (fun k => (bare_frequency_pos p _).ne')⟩ <;> fun_prop

include p in
/-- Recover the longitudinal cosine from Ω² and the two transverse
cosines, then use independent coordinate reflections of the time kernel. -/
theorem data_fiber211 (x y : SlabWave) (h : variables211 ν x=variables211 ν y) :
    real211 ν x=real211 ν y ∧ imag211 ν x=imag211 ν y := by
  obtain ⟨e,t⟩ := Prod.mk.inj h
  obtain ⟨b,c⟩ := Prod.mk.inj t
  rw [bare_frequency_square p,bare_frequency_square p] at e
  unfold limitingNormalMass at e
  dsimp only at e
  rw [b,c] at e
  have a : (fourier 1 x.1).re=(fourier 1 y.1).re := by linarith only [e]
  have w : ω x=ω y := by simp only [bareFrequency,limitingNormalMass,a,b,c]
  have v : d206 ν x true=d206 ν y true := by simp only [d206,w,h_cos211 p a b c]
  simp only [real211,imag211,w,v,and_self]

include p in
theorem conjugate211 (k : SlabWave) : d206 ν k false=conj (d206 ν k true) := by
  unfold d206
  rw [map_sub,map_mul,map_ofNat,←integral_conj]
  simp only [lineRate,waveSign,if_true,Bool.false_eq_true,if_false,map_mul,map_div₀,
    map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_conj,
    h_real205 p,Complex.ofReal_neg,neg_neg,mul_neg,neg_mul]

end
end SlabHeat3D.EulerSum
