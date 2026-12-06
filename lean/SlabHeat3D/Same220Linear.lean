import SlabHeat3D.Down220Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "N" => (n:ℝ)
open scoped ContDiff Interval

open Fin.CommRing

variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B

include p a in
/-- Linearity of (212) on the four actual curves used below.
Group the return with the adjacent descent before taking norms. -/
theorem four_clock220 (hn : 0<n) (hb : 0≤B) {e f r u v y : ℝ → H}
    (cf : Continuous f) (cr : Continuous r) (cu : Continuous u) (cv : Continuous v)
    (cy : ContinuousOn y (Icc 0 B))
    (eq : e=(N*ε^2) • f-(N • r+(N*ε) • u+(N • y+(N*ε^2) • v))) :
    ‖F e-(N*ε^2) • F f‖≤
      ‖N • F r‖+‖(N*ε) • F u‖+‖N • F y+(N*ε^2) • F v‖ := by
  have sm (z : ℝ) {w : ℝ → H} (h : ContinuousOn w (Icc 0 B)) :
      ContinuousOn (z • w) (Icc 0 B) := h.const_smul z
  have c₁ := sm N cr.continuousOn
  have c₂ := sm (N*ε) cu.continuousOn
  have c₃ := sm N cy
  have c₄ := sm (N*ε^2) cv.continuousOn
  rw [eq,slab_read_sub p zero_le_one a hn hb (sm (N*ε^2) cf.continuousOn)
    (show ContinuousOn (N • r+(N*ε) • u+(N • y+(N*ε^2) • v)) (Icc 0 B) from
      (c₁.add c₂).add (c₃.add c₄)),
    slab_read_add p zero_le_one a hn hb
      (show ContinuousOn (N • r+(N*ε) • u) (Icc 0 B) from c₁.add c₂)
      (show ContinuousOn (N • y+(N*ε^2) • v) (Icc 0 B) from c₃.add c₄),
    slab_read_add p zero_le_one a hn hb c₁ c₂,slab_read_add p zero_le_one a hn hb c₃ c₄,
    sub_right_comm,slab_read_smul p zero_le_one a hn,sub_self,zero_sub,norm_neg]
  simp only [slab_read_smul p zero_le_one a hn]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end
end SlabHeat3D.EulerSum
