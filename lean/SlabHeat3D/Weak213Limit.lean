import SlabHeat3D.Weak213Bound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}
variable {k : ℕ}
local notation "X" => fun n => ComplexSlots (J n) (k+2)

include scale in
/-- R24 (213), first assertion, for each fixed degree used by the tower.
The tensors need not be symmetric. The H¹ bound is in the normalized
coefficient norm, with no second derivative or zero endpoint condition. -/
theorem weak_drift213 (hb : 0<B)
    (x d : ∀ n,3*ε n<ν^4 → ℝ → X n) {R : ℝ}
    (h : ∀ᶠ n in atTop,∀ s,Time213 B (x n s) (d n s) ∧
      (∫ t in (0:ℝ)..B,layerSize (x n s t)^2)≤R ∧
      (∫ t in (0:ℝ)..B,layerSize (d n s t)^2)≤R) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      slabRead ν 1 (ε n) B (fun t => complexObservable p zero_le_one (a n) (W n s)
        (harmonicAction (W n s) (x n s t))) else 0) atTop (𝓝 0) := by
  have e := coupling198 a scale
  have t := e.const_mul 3
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ (rate_zero213 e ν B k R)
  filter_upwards [h,t.eventually (gt_mem_nhds (pow_pos p 4)),
    eventually_gt_atTop 0,small199 (ν:=ν) a scale (k+3)] with n q s hn sm
  rw [dif_pos s]
  exact bound213 p (a n) s hn hb (sm (k+3) (by simp)) (q s).1 (q s).2.1 (q s).2.2

end
end SlabHeat3D.EulerSum
