import SlabHeat3D.HaarScalarKernel
import SlabHeat3D.ThreeLegConvolution
import SlabHeat3D.ResonanceDensity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "pairLaw" => waveLaw.prod waveLaw

private theorem phase_product (ν u : ℝ) (a : SlabWave) (z : SlabWave × SlabWave) :
    Complex.exp (((u*collisionPhase ν (a,z):ℝ):ℂ)*Complex.I)=
    legPhase ν u true a*legProduct a (legPhase ν u true) (legPhase ν u false)
      (legPhase ν u false) z := by
  rw [phase_four]
  simp only [legProduct,legPhase,waveSign,if_true,Bool.false_eq_true,if_false,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Time majorant after fixing the first leg, uniform in that leg. -/
theorem fixed_cosine_decay {ν : ℝ} (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ a : SlabWave,∀ u : ℝ,0≤u →
      ‖∫ z,(Real.cos (u*collisionPhase ν (a,z)):ℂ) ∂pairLaw‖≤C*(1+u)^(-(7/6:ℝ)) := by
  obtain ⟨C,c,b⟩ := Dispersion.scalar_decay (b:=ν^2) (sq_pos_of_pos p)
  refine ⟨C,c,fun a u hu => ?_⟩
  let F := fun z : SlabWave × SlabWave =>
    Complex.exp (((u*collisionPhase ν (a,z):ℝ):ℂ)*Complex.I)
  have t : Continuous F := by
    have v := phase_four_cont ν
    unfold F
    fun_prop
  have e : (∫ z,Real.cos (u*collisionPhase ν (a,z)) ∂pairLaw)=(∫ z,F z ∂pairLaw).re := by
    have i : Integrable F pairLaw := t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine Eq.trans ?_ (integral_re i)
    exact integral_congr_ae (Eventually.of_forall fun z => (Complex.exp_ofReal_mul_I_re _).symm)
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,e]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold F
  simp_rw [phase_product]
  rw [integral_const_mul,norm_mul,leg_phase_unit,one_mul]
  refine three_leg_bound a (leg_phase_cont _ _ _) (leg_phase_cont _ _ _) (leg_phase_cont _ _ _)
    (fun _ => (leg_phase_unit ..).le) (fun _ => (leg_phase_unit ..).le)
    (fun _ => (leg_phase_unit ..).le) (by positivity) (fun h => ?_)
  rw [leg_scalar_kernel,Real.rpow_neg (by positivity : 0≤1+u),←div_eq_mul_inv]
  apply (le_div_iff₀ (dispersion_weight_pos hu)).mpr
  rw [mul_comm]
  exact b _ ⟨le_rfl,le_rfl⟩ u hu true h

end
end SlabHeat3D
