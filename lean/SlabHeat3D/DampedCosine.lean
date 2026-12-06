import SlabHeat3D.FourRecordLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- R6 after (53), before extracting the factor π. -/
def resonanceKernel (η a : ℝ) : ℝ := η/(η^2+a^2)

theorem damped_cosine_integral {η : ℝ} (h : 0<η) (a : ℝ) :
    (∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*(Real.cos (u*a):ℂ))=
      (resonanceKernel η a:ℂ) := by
  let z : ℂ := η-a*Complex.I
  have hz : 0<z.re := by simpa [z] using h
  have m : Integrable (laplaceWeight z) (volume.restrict (Ioi (0:ℝ))) := by
    simpa only [mul_one,IntegrableOn] using
      laplace_integrable_of_bounded hz (q:=fun _ => 1) continuous_const
        (fun _ _ => le_refl ‖(1:ℂ)‖)
  have v : (∫ u in Ioi (0:ℝ),laplaceWeight z u)=z⁻¹ := by
    simpa only [timeLaplace,mul_one,one_div] using laplace_constant hz 1
  have e (u : ℝ) : Real.exp (-η*u)*Real.cos (u*a)=(laplaceWeight z u).re := by
    rw [laplaceWeight,Complex.exp_re]
    simp [z,mul_comm]
  simp_rw [←Complex.ofReal_mul,e]
  rw [integral_complex_ofReal]
  have t : (∫ u in Ioi (0:ℝ),(laplaceWeight z u).re)=(z⁻¹).re :=
    (integral_re m).trans (congrArg Complex.re v)
  rw [t,Complex.inv_re,Complex.normSq_apply]
  simp [z,resonanceKernel,sq]

end
end SlabHeat3D
