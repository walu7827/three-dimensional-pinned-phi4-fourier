import SlabHeat3D.Haar205Sample
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

/-- The momentum row of h_t exp(-tJ), in the original energy coordinates. -/
def returnWave205 (ν t : ℝ) (k : SlabWave) (j : Bool) :=
  h205 ν t k*barePolarFlow ν t (0,k) true j

theorem omega_cont205 (ν : ℝ) : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) := by
  unfold bareFrequency limitingNormalMass
  fun_prop

theorem polar_cont205 (ν : ℝ) (i j : Bool) :
    Continuous (fun x : ℝ × SlabWave => barePolarFlow ν x.1 (0,x.2) i j) := by
  have c : Continuous (fun x : ℝ × SlabWave => bareFrequency ν (0,x.2)) :=
    (omega_cont205 ν).comp continuous_snd
  unfold barePolarFlow polarSymbol lineRate
  fun_prop (disch:=assumption)

theorem return_cont205 (p : 0<ν) (j : Bool) :
    Continuous (fun x : ℝ × SlabWave => returnWave205 ν x.1 x.2 j) :=
  (h_cont205 p).mul (polar_cont205 ν true j)

theorem return_sym205 (p : 0<ν) (t : ℝ) (k : SlabWave) (j : Bool) :
    conj (returnWave205 ν t (-k) j)=returnWave205 ν t k j := by
  have r : bareFrequency ν (0,-k)=bareFrequency ν (0,k) := reverse_frequency ν (0,k)
  rw [returnWave205,returnWave205,map_mul,h_even205 p,h_real205 p]
  unfold barePolarFlow
  rw [r]
  congr 1
  cases j <;> simp only [polarSymbol,Fintype.sum_bool,lineRate,waveSign,energyPolar,
    Bool.false_eq_true,if_true,if_false,map_add,map_mul,map_div₀,map_neg,map_one,
    ←Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,Complex.ofReal_one,neg_neg] <;> ring_nf

theorem return_decay205 (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ IntegrableOn (fun t : ℝ => C*(1+t)^(-(7:ℝ)/6)) (Ioi 0) ∧
      ∀ t : ℝ,0≤t → ∀ k j,‖returnWave205 ν t k j‖≤C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨D,d,v⟩ := h_decay205 p
  refine ⟨D*2,by positivity,?_,fun t ht k j => ?_⟩
  · have h := ((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage
      (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7:ℝ)/6< -1) zero_lt_one)
    rw [show (fun x : ℝ => 1+x) ⁻¹' Set.Ioi 1=Set.Ioi 0 by ext; simp] at h
    exact Integrable.const_mul h _
  · rw [returnWave205,norm_mul,mul_right_comm D]
    exact mul_le_mul (v t ht k) (bare_rotation_unit _ _ _ _ _) (norm_nonneg _) (by positivity)

theorem return_tail205 (p : 0<ν) {r : ℝ} (hr : 0<r) :
    ∀ᶠ T : ℝ in atTop,∀ k j,
      ‖(∫ t in Ioi (0:ℝ),returnWave205 ν t k j)-
        (∫ t in Icc (0:ℝ) T,returnWave205 ν t k j)‖≤r := by
  obtain ⟨C,_,_,a⟩ := return_decay205 p
  have l : Tendsto (fun T : ℝ => C*(6*(1+T)^(-(1:ℝ)/6))) atTop (𝓝 0) := by
    have v := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
    simpa only [Function.comp_def,id_eq,mul_zero,neg_div] using (v.const_mul 6).const_mul C
  filter_upwards [eventually_ge_atTop 0,l.eventually_lt_const hr] with T ht u k j
  rw [integral_Icc_eq_integral_Ioc]
  exact (bare_time_tail ht (W:=fun t => returnWave205 ν t k j)
    (fun _ => (return_cont205 p j).curry_left.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun t h => a t h k j)).2.trans u.le

end
end SlabHeat3D.EulerSum
