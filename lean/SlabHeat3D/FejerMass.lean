import SlabHeat3D.FejerCircle
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

abbrev FejerPair (n : ℕ) := Fin (n+1) × Fin (n+1)

def fejerFreq {n : ℕ} (r : FejerPair n) : ℤ := (r.1.val:ℤ)-r.2.val

theorem fejer_expand (n : ℕ) (x y : WaveCircle) :
    (fejerKernel n x y:ℂ)=∑ r : FejerPair n,
      fourier (fejerFreq r) x*(conj (fourier (fejerFreq r) y)/((n:ℂ)+1)) := by
  rw [fejerKernel,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    Complex.ofReal_pow,←Complex.mul_conj',fejerWave,map_sum,sum_mul,Fintype.sum_prod_type]
  simp only [mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [fejerFreq,sub_eq_add_neg,fourier_add,fourier_neg,map_mul,starRingEnd_self_apply]
  ring

theorem wave_cont_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : WaveCircle → E} (h : Continuous f) : Integrable f waveHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fejer_mass (n : ℕ) (x : WaveCircle) :
    (∫ y,fejerKernel n x y ∂waveHaar)=1 := by
  have term (r : FejerPair n) :
      (∫ y,conj (fourier (fejerFreq r) y) ∂waveHaar)=if r.1=r.2 then 1 else 0 := by
    simpa only [fejerFreq,sub_eq_add_neg,fourier_add,fourier_neg,map_mul,starRingEnd_self_apply,
      mul_comm,eq_comm] using normal_haar_pair r.2 r.1
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [fejer_expand]
  rw [integral_finset_sum _ (fun _ _ => wave_cont_integrable (by fun_prop))]
  simp_rw [integral_const_mul,integral_div,term]
  rw [Fintype.sum_prod_type]
  simp [ite_div,mul_ite,fejerFreq]
  field_simp

end
end SlabHeat3D
