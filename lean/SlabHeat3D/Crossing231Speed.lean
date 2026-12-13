import SlabHeat3D.Crossing232Tests
import SlabHeat3D.Crossing231Polar
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate

theorem speed231 (s : Bool) (k ν X : ℝ) (y z : WaveCircle) :
    let e := fourier 1 (k:WaveCircle)
    let ω := bandFrequency (limitingNormalMass ν y z) k
    2*((((-1/2*conj (energyPolar s true)*(energyPolar s false/(ω:ℂ)))*
      (conj (1+e)*(e-1))).re):ℂ)=
      polar231 (current231 ν) (X,(k:WaveCircle),y,z) s := by
  intro e ω
  have w : polar231 (current231 ν) (X,(k:WaveCircle),y,z) s=
      if s then ((Real.sin k/ω:ℝ):ℂ) else ((-Real.sin k/ω:ℝ):ℂ) := by
    cases s
    · change current231 ν (X,-(k:WaveCircle),y,z)=_
      rw [←AddCircle.coe_neg,current_coe231]
      simp only [Bool.false_eq_true,if_false,ω,bandFrequency,Real.sin_neg,Real.cos_neg]
    · exact current_coe231 _ _ _ _ _
  have a : e.im=Real.sin k := by
    have h := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at h
    rw [show e=_ from h,Complex.exp_ofReal_mul_I_im]
  rw [w]
  have sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have c : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by exact_mod_cast sq
  cases s <;> simp [energyPolar,Complex.mul_re,Complex.mul_im,a,div_eq_mul_inv] <;>
    field_simp <;> ring_nf <;> rw [c] <;> ring

end
end SlabHeat3D
