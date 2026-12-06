import SlabHeat3D.Haar205Limit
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
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- R23 (205) on the actual open board. Choose one fixed large cutoff
from both tail estimates, then increase n. No cutoff remains in the result. -/
theorem board_limit205 (hb : 0<B) (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      tensorEstimate201 (W n s) η x b →
        layerSize (leg194 (localMatrix203 (W n s) B-infiniteBoard205 ν) h x)<δ := by
  let r := δ/2/(|b|+1)
  have rp : 0<r := by unfold r; positivity
  obtain ⟨T,u,v⟩ := ((board_cut205 p a scale hd aspect hb η b (half_pos hδ)).and
    (periodic_limit205 p (clock_transverse_growth hd m aspect) rp)).exists
  filter_upwards [u,v] with n c d s k h x hx
  let A := localMatrix203 (W n s) B
  let P := periodicCut205 (n:=n) (M:=m n) ν T
  let F := infiniteBoard205 (n:=n) (M:=m n) ν
  have e : leg194 (A-F) h x=leg194 (A-P) h x+leg194 (P-F) h x := by
    rw [show A-F=A-P+(P-F) by abel]
    exact (mark204 h x).map_add _ _
  change layerSize (leg194 (A-F) h x)<δ
  rw [e]
  refine (add_size202 _ _).trans_lt ((add_lt_add_of_lt_of_le (c s k h x hx) ?_).trans_eq
    (add_halves δ))
  refine (leg_size202 _ h x).trans ((mul_le_mul d
    (hx.1.trans ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)))
    (layer_size_nonneg _) rp.le).trans_eq ?_)
  exact div_mul_cancel₀ _ (by positivity)

end
end SlabHeat3D.EulerSum
