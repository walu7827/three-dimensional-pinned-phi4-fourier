import SlabHeat3D.Join199Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)

variable (B : ℝ)
local notation "R₀" => growingWindows B n

theorem sum_eq199 (hn : 0<n) (hb : 0≤B) (L : ℕ) (η : ℝ) (x : ComplexSlots J 2) :
    retainedRead p zero_le_one a s (η/n) (B*n) R₀ (fun _ => 1) x (L-1)-
      paper199 p a s B L η x-
      (initialGap199 p a s B η x+∑ i ∈ range (L-1),discarded196 p a s B η (i+1) x)=
      ∑ i ∈ range (L-1),(weightedGap199 p a s B η i x+downGap199 p a s B η x (i+1)) := by
  simp_rw [←layer_eq199 p a s B hn hb η x]
  rw [sum_sub_distrib,sum_sub_distrib,retainedRead,paper199,initialGap199]
  abel

end
end SlabHeat3D.EulerSum
