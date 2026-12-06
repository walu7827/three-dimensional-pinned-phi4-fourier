import SlabHeat3D.Balance224Clock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- Integrated Cauchy–Schwarz in quadratic form, including zero mass. -/
theorem quadratic224 {B : ℝ} {m f h : ℝ → ℝ}
    (cm : Continuous m) (cf : Continuous f) (ch : Continuous h)
    (q : ∀ u : ℝ,∀ r ∈ Icc (0:ℝ) B,0≤m r*(u*u)+(-2*f r)*u+h r) :
    (∫ r in Icc (0:ℝ) B,f r)≤
      Real.sqrt (∫ r in Icc (0:ℝ) B,m r)*Real.sqrt (∫ r in Icc (0:ℝ) B,h r)
    := by
  let M := ∫ r in Icc (0:ℝ) B,m r
  let V := ∫ r in Icc (0:ℝ) B,f r
  let H := ∫ r in Icc (0:ℝ) B,h r
  have z (u : ℝ) : 0≤M*(u*u)+(-2*V)*u+H := by
    have b : 0≤∫ r in Icc (0:ℝ) B,(m r*(u*u)+(-2*f r)*u+h r) :=
      setIntegral_nonneg measurableSet_Icc (q u)
    erw [integral_add ((cm.mul_const (u*u)).add ((cf.const_mul (-2)).mul_const u)).integrableOn_Icc
      ch.integrableOn_Icc,integral_add (cm.mul_const (u*u)).integrableOn_Icc
      ((cf.const_mul (-2)).mul_const u).integrableOn_Icc,integral_mul_const,integral_mul_const,
      integral_const_mul] at b
    exact b
  have e := discrim_le_zero z
  unfold discrim at e
  have b : V^2≤M*H := by linarith
  have hp : 0≤H := by simpa using z 0
  change V≤Real.sqrt M*Real.sqrt H
  rw [mul_comm (Real.sqrt M),←Real.sqrt_mul hp,mul_comm H]
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs V) ▸ Real.sqrt_le_sqrt b)

end
end SlabHeat3D.EulerSum
