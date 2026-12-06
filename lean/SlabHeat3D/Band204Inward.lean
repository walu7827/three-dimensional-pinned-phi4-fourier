import SlabHeat3D.Band204Step
import SlabHeat3D.Band204Zero
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false
variable {ν η b : ℝ}

local notation "W" => Board204 ν η b
local notation "R" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s
local notation "H" => fun u : W => physicalHartree u.n u.M u.p zero_le_one u.a u.s
local notation "C" => fun u : W => (energyDriftMatrix (R u))ᵀ
local notation "L" => comap (fun u : W => u.n) atTop

theorem inward204 (d r : ℕ) :
    Small204 (fun u : W => mom204 (mask204 d)*C u^r) := by
  induction d generalizing r with
  | zero => exact zero204 r
  | succ d ih =>
    have q := (ih r).left (fun u => mom204 (mask204 d*H u)) (forwardCost ν 1^2)
      (fun u => (mom_norm204 _).trans (inside_norm204 u.p u.a u.s d))
    have t := (((ih (r+2)).add (zero204 (r+1))).add q).left
      (fun u => mom204 ((edge204 d (H u))ᵀ)) (forwardCost ν 1^2+forwardCost ν 1^2)
      (fun u => (mom_norm204 _).trans (by rw [transpose_norm192]; exact edge_norm204 u.p u.a u.s d))
    apply ((ih r).sub t).eq
    have lim : Tendsto (fun u : W => u.n) L atTop := tendsto_comap
    exact (lim.eventually (eventually_gt_atTop (2*d+2))).mono fun u hn =>
      (step_band204 u.p u.a u.s hn r).symm

theorem momentum204 (d : ℕ) :
    Small204 (fun _ : W => mom204 (mask204 d)) := by
  simpa only [pow_zero,mul_one] using (inward204 (ν:=ν) (η:=η) (b:=b) d 0)

theorem energy204 (d : ℕ) :
    Small204 (fun u : W => low204 (mask204 d*R u)) := by
  have v := inward204 (ν:=ν) (η:=η) (b:=b) d 1
  simp only [pow_one] at v
  apply (v.add (momentum204 0)).eq
  have lim : Tendsto (fun u : W => u.n) L atTop := tendsto_comap
  exact (lim.eventually (eventually_gt_atTop 0)).mono fun u hn => first204 u.p u.a u.s hn d

end
end SlabHeat3D.EulerSum
