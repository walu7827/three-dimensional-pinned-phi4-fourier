import SlabHeat3D.Polar206Blocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "B∞" => infiniteSymbol205 ν

/-- The original scalar in (206), with the same sign as exp(-tJ). -/
def d206 (ν : ℝ) (k : SlabWave) (s : Bool) :=
  -3*Complex.I*(waveSign s:ℂ)*h205 ν 0 k/(bareFrequency ν (0,k):ℂ)-
    3*(∫ t in Ioi (0:ℝ),h205 ν t k*Complex.exp (lineRate (bareFrequency ν (0,k)) s*t))

def diagonal206 (ν : ℝ) : Sym := fun k => Matrix.of (polarSymbol (d206 ν k))

theorem return_integrable206 (p : 0<ν) (k : SlabWave) (j : Bool) :
    IntegrableOn (fun t => returnWave205 ν t k j) (Ioi (0:ℝ)) := by
  obtain ⟨_,_,a,b⟩ := return_decay205 p
  refine a.integrable.mono' (return_cont205 p j).curry_left.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact b t ht.le k j

private theorem momentum206 (p : 0<ν) (k : SlabWave) (s : Bool) :
    (∑ j,(∫ t in Ioi (0:ℝ),returnWave205 ν t k j)*energyPolar s j)=
      (∫ t in Ioi (0:ℝ),h205 ν t k*Complex.exp (lineRate (ω k) s*t))*energyPolar s true := by
  simp_rw [←integral_mul_const]
  rw [←integral_finset_sum _ (fun j _ => (return_integrable206 p k j).integrable.mul_const _)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [returnWave205,barePolarFlow,mul_assoc,←mul_sum,polar_symbol_action]

private theorem weights206 (s : Bool) :
    conj (energyPolar s false)*energyPolar s true= -Complex.I*(waveSign s:ℂ)/2 ∧
    conj (energyPolar s true)*energyPolar s true=(1:ℂ)/2 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  cases s <;> simp only [energyPolar,waveSign,Bool.false_eq_true,if_false,if_true,map_div₀,
    Complex.conj_ofReal,map_one,map_neg,Complex.conj_I,div_mul_div_comm,e,neg_neg,
    Complex.ofReal_neg,Complex.ofReal_one] <;> norm_num [Complex.I_mul_I]

theorem diagonal_read206 (p : 0<ν) (k : SlabWave) (s : Bool) :
    diag206 (B∞ k) s=d206 ν k s := by
  have a : (∑ j,B∞ k true j*energyPolar s j)=
      -6*((∫ t in Ioi (0:ℝ),h205 ν t k*Complex.exp (lineRate (ω k) s*t))*energyPolar s true) := by
    simp only [infiniteSymbol205,of_apply,if_true,mul_assoc,←mul_sum,momentum206 p]
  have b : (∑ j,B∞ k false j*energyPolar s j)=
      6*(ω k:ℂ)⁻¹*h205 ν 0 k*energyPolar s true := by simp [infiniteSymbol205]
  rw [diag206,Fintype.sum_bool,a,b,d206]
  obtain ⟨u,v⟩ := weights206 s
  rw [show ∀ z : ℂ,conj (energyPolar s true)*(-6*(z*energyPolar s true))=
      -6*z*(conj (energyPolar s true)*energyPolar s true) from fun _ => by ring,
    show ∀ z : ℂ,conj (energyPolar s false)*(z*energyPolar s true)=
      z*(conj (energyPolar s false)*energyPolar s true) from fun _ => by ring,u,v]
  ring

theorem diagonal_eq206 (p : 0<ν) (k : SlabWave) :
    diagonal206 ν k=block206 (B∞ k) true true+block206 (B∞ k) false false := by
  rw [diagonal_block206,diagonal_block206,diagonal_read206 p,diagonal_read206 p]
  ext i j
  simp only [diagonal206,polarSymbol,proj206,of_apply,Fintype.sum_bool,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,mul_assoc]

end
end SlabHeat3D.EulerSum
