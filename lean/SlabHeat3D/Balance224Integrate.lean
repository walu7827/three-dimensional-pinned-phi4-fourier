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

/-- Integrate the two real identities together, retaining the two
nonnegative endpoint contributions until the last inequality. -/
theorem integrate224 {B a b t : ℝ} (hb : 0≤B) {m l u v f : ℝ → ℝ}
    (cm : Continuous m) (cl : Continuous l) (cu : Continuous u) (cv : Continuous v)
    (cf : Continuous f)
    (hu : 0≤∫ r in Icc (0:ℝ) B,u r) (hv : 0≤∫ r in Icc (0:ℝ) B,v r)
    (h : ∀ r ∈ Icc (0:ℝ) B,a*m r+b*l r+(u r+v r)≤f r+t) :
    a*(∫ r in Icc (0:ℝ) B,m r)+b*(∫ r in Icc (0:ℝ) B,l r)≤
      (∫ r in Icc (0:ℝ) B,f r)+t*B := by
  have e := setIntegral_mono_on (μ:=volume) (s:=Icc (0:ℝ) B)
    ((((cm.const_mul a).add (cl.const_mul b)).add (cu.add cv)).integrableOn_Icc)
    ((cf.add (continuous_const (y:=t))).integrableOn_Icc) measurableSet_Icc h
  simp only [Pi.add_apply] at e
  erw [integral_add ((cm.const_mul a).add (cl.const_mul b)).integrableOn_Icc
      (cu.add cv).integrableOn_Icc,
    integral_add (cm.const_mul a).integrableOn_Icc (cl.const_mul b).integrableOn_Icc,
    integral_add cu.integrableOn_Icc cv.integrableOn_Icc,
    integral_add cf.integrableOn_Icc continuous_const.integrableOn_Icc,
    integral_const_mul,integral_const_mul,setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left hb,smul_eq_mul] at e
  linarith

end
end SlabHeat3D.EulerSum
