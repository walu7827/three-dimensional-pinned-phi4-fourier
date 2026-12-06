import SlabHeat3D.Polar206Diagonal
import SlabHeat3D.RemoveTimeDamping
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
local notation "μ" => volume.restrict (Ioi (0:ℝ))

open private shifted_power from SlabHeat3D.RemoveTimeDamping

def loss208 (ν : ℝ) (k : SlabWave) := -(d206 ν k true).re

def oscillation208 (ν t : ℝ) (k : SlabWave) :=
  (Real.cos (t*bareFrequency ν (0,k)):ℂ)*h205 ν t k

include p in
theorem loss_cont208 : Continuous (loss208 ν) := by
  have c : Continuous (fun k => d206 ν k true) := by
    simp_rw [←diagonal_read206 p,diag206]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (continuous_finset_sum _ fun j _ => (symbol_cont205 p i j).mul continuous_const)
  exact (Complex.continuous_re.comp c).neg

include p in
theorem oscillation_cont208 : Continuous (fun x : ℝ × SlabWave => oscillation208 ν x.1 x.2) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
    (continuous_fst.mul (w.comp continuous_snd)))).mul (h_cont205 p)

include p in
theorem majorant208 :
    ∃ b : ℝ → ℝ,Integrable b μ ∧ ∀ t,0<t → ∀ k,‖h205 ν t k‖≤b t ∧
      ‖oscillation208 ν t k‖≤b t := by
  obtain ⟨C,_,h⟩ := h_decay205 p
  refine ⟨_,(shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C,fun t ht k =>
    ⟨h t ht.le k,?_⟩⟩
  rw [oscillation208,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (h t ht.le k)

include p in
theorem loss_time208 (k : SlabWave) (s : Bool) :
    ((-(d206 ν k s).re:ℝ):ℂ)=3*(∫ t in Ioi (0:ℝ),oscillation208 ν t k) := by
  let g := fun t : ℝ => h205 ν t k*Complex.exp (lineRate (ω k) s*t)
  have c : Continuous g := ((h_cont205 p).curry_left (y:=k)).mul (by fun_prop)
  obtain ⟨b,i,h⟩ := majorant208 p
  have j : Integrable g μ := by
    refine i.mono' c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [g,norm_mul,Complex.norm_exp,lineRate] using (h t ht k).1
  have u (t : ℝ) : ((g t).re:ℂ)=oscillation208 ν t k := by
    have a := Complex.conj_eq_iff_im.mp (h_real205 p t k)
    have d := Complex.conj_eq_iff_re.mp (h_real205 p t k)
    have e : (Complex.exp (lineRate (ω k) s*t)).re=Real.cos (t*ω k) := by
      cases s <;> simp [Complex.exp_re,lineRate,waveSign,mul_comm]
    simp only [g,Complex.mul_re,a,zero_mul,sub_zero,e,Complex.ofReal_mul,d,oscillation208]
    ring
  simp_rw [←u]
  rw [integral_complex_ofReal,show (∫ t,(g t).re ∂μ)=(∫ t,g t ∂μ).re from integral_re j]
  have a := Complex.conj_eq_iff_im.mp (h_real205 p 0 k)
  unfold d206 g
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im,a]

end
end SlabHeat3D.EulerSum
