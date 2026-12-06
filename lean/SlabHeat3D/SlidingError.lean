import SlabHeat3D.SlidingRows
import SlabHeat3D.SlidingPartition
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
def slideCost (p k : ℤ) (c : ℂ) (L n : ℕ) :=
  positionCost p c L n+‖c‖*Real.sqrt (2*|(k:ℝ)|/L)

theorem slide_cost_nonneg (p k : ℤ) (c : ℂ) (L n : ℕ) : 0≤slideCost p k c L n := by
  unfold slideCost positionCost
  positivity

def slideError (t : SlabMode) (L : ℕ) (r b : N) :=
  slideWeight L b r*t.coeff (rowPosition r)-
    t.coeff (rowPosition b)*slideWeight L b (r+(t.normal:N))

theorem slide_error_bound {L : ℕ} (pos : 0<L) (h : L≤n+1) (t : SlabMode)
    (p : ℤ) (c : ℂ) (hc : ∀ X,t.coeff X=c*fourier p (unitAngle X)) (r : N) :
    cLength (slideError t L r)≤slideCost p t.normal c L n := by
  let w := fun b => slideWeight L b r
  let d := fun b => w b-slideWeight L b (r+(t.normal:N))
  let f := fun b => (t.coeff (rowPosition r)-t.coeff (rowPosition b))*w b
  let g := fun b => t.coeff (rowPosition b)*d b
  have e : slideError t L r=f+g := by
    funext b
    simp only [slideError,Pi.add_apply,f,g,d,w]
    ring
  have a : cLength w=1 := by
    unfold cLength cMass w
    rw [slide_partition pos h,Real.sqrt_one]
  have u : cLength f≤positionCost p c L n*cLength w := by
    apply packet_diag_bound (by unfold positionCost; positivity)
    intro b
    dsimp only [f]
    rw [norm_mul,hc,hc]
    by_cases hr : (r-b).val<L
    · exact mul_le_mul_of_nonneg_right (sliding_row_error p c b r hr) (norm_nonneg _)
    · simp [w,slideWeight,slideBit,hr]
  have v : cLength g≤‖c‖*cLength d := by
    apply packet_diag_bound (norm_nonneg _)
    intro b
    dsimp only [g]
    rw [norm_mul,hc,norm_mul,show ‖fourier p (unitAngle (rowPosition b))‖=1 from Circle.norm_coe _,mul_one]
  rw [a,mul_one] at u
  rw [e]
  exact (coeff_add f g).trans (add_le_add u (v.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (slide_commutator pos h r t.normal)) (norm_nonneg c))))

end
end SlabHeat3D
