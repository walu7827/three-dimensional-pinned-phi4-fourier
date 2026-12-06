import SlabHeat3D.Bulk205Kernel
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ν R : ℝ} (p : 0<ν)
set_option quotPrecheck false
local notation "W" => Sample205 ν R
local notation "L" => comap (fun u : W => u.ε) (𝓝 0)
local notation "dₚ" => fun u : W => @phaseDepth205 u.n u.M
local notation "U" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s

include p in
theorem kernel_approx205 (b : Bool) :
    Approx205 L dₚ dₚ (fun u => kernel197 (U u) u.t b)
      (fun u => periodicKernel205 ν u.t b) := by
  have r := reading205 (R:=R) p false
  have v := (r.mul flow_approx205).mul r.tr
  have g := ((reading205 p b).tr.mul ((v.had v).had v)).mul (reading205 p true)
  simp only [kernel_eq205,periodicKernel205,rotation205 p]
  exact g

include p in
theorem return_approx205 :
    Approx205 L dₚ dₚ (fun u => returnMatrix203 (U u) u.t)
      (fun u => periodicReturn205 ν u.t) := by
  have v := (kernel_approx205 (R:=R) p true).mul flow_approx205.tr
  have e (u : W) : (NormedSpace.exp (u.t • (bareSpin (n:=u.n) (M:=u.M) ν)ᵀ))ᵀ=bareRotation ν u.t := by
    rw [←rotation205 p,transpose_transpose]
  simp only [e] at v
  exact v

end
end SlabHeat3D.EulerSum
