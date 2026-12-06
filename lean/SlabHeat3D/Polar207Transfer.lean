import SlabHeat3D.Polar206Approx
import SlabHeat3D.Polar207Leg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))

include scale in
/-- Compare both product orders using exactly the widened (204) band.
In particular there is no (201) hypothesis on Z applied to the input. -/
theorem comm_limit207 (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      tensorEstimate201 (W n s) η x b →
        layerSize (leg194 (comm207 (energyDriftMatrix (W n s))ᵀ (Z206 ν)-
          (infiniteBoard205 ν-D206 ν)) h x)<δ := by
  have z := exchange_approx206 p
  have d := drift_approx205 (ν:=ν) (R:=0)
  have q := (d.mul z).add ((z.mul d).scale (fun _ => -1) 1 zero_le_one (fun _ => by norm_num))
  simp only [neg_one_smul,←sub_eq_add_neg] at q
  filter_upwards [transfer205 (m:=m) p a scale q η b hδ] with n v
  intro s k h x hx
  rw [board_exchange206 p]
  exact v s 0 ⟨le_rfl,le_rfl⟩ k h x hx

end
end SlabHeat3D.EulerSum
