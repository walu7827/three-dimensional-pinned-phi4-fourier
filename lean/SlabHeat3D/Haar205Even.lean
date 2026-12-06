import SlabHeat3D.Haar205Mass
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

private theorem wave_neg205 (h : RelativeStep) (k : SlabWave) :
    stepWave h (-k)=conj (stepWave h k) := by
  have a (m : ℤ) (x : WaveCircle) : fourier m (-x)=conj (fourier m x) := by
    rw [fourier_apply,smul_neg]
    exact fourier_neg'
  simp only [stepWave,Prod.fst_neg,Prod.snd_neg,a,map_mul]

private theorem step_neg205 (h : RelativeStep) (k : SlabWave) :
    stepWave (-h) k=conj (stepWave h k) := by
  simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,map_mul]

private theorem coeff_sym205 (p : 0<ν) (t : ℝ) (h : RelativeStep) :
    localCoefficient (link205 ν t) 0 (-h)=localCoefficient (link205 ν t) 0 h ∧
    conj (localCoefficient (link205 ν t) 0 h)=localCoefficient (link205 ν t) 0 h := by
  have a (k : SlabWave) : link205 ν t (0,-k)=link205 ν t (0,k) := by
    rw [link_cos205 p,link_cos205 p,show bareFrequency ν (0,-k)=bareFrequency ν (0,k)
      from reverse_frequency ν (0,k)]
  have b (k : SlabWave) : conj (link205 ν t (0,k))=link205 ν t (0,k) := by
    rw [link_cos205 p]
    simp only [map_div₀,map_pow,Complex.conj_ofReal]
  have r := reverse_wave_law.integral_comp (MeasurableEquiv.neg SlabWave).measurableEmbedding
    (fun k => link205 ν t (0,k)*conj (stepWave h k))
  unfold localCoefficient
  rw [←integral_conj]
  simp only [a,wave_neg205,step_neg205,map_mul,b,starRingEnd_self_apply] at r ⊢
  exact ⟨r,r⟩

theorem h_even205 (p : 0<ν) (t : ℝ) (k : SlabWave) : h205 ν t (-k)=h205 ν t k := by
  unfold h205 haarCube205
  rw [←(Equiv.neg RelativeStep).tsum_eq (fun h => stepWave h k*localCoefficient (link205 ν t) 0 h^3)]
  exact tsum_congr fun h => by
    change _=stepWave (-h) k*localCoefficient (link205 ν t) 0 (-h)^3
    rw [wave_neg205,step_neg205,(coeff_sym205 p t h).1]

theorem h_real205 (p : 0<ν) (t : ℝ) (k : SlabWave) : conj (h205 ν t k)=h205 ν t k := by
  refine Eq.trans ?_ (h_even205 p t k)
  unfold h205 haarCube205
  rw [Complex.conj_tsum]
  exact tsum_congr fun h => by rw [map_mul,map_pow,(coeff_sym205 p t h).2,wave_neg205]

end
end SlabHeat3D.EulerSum
