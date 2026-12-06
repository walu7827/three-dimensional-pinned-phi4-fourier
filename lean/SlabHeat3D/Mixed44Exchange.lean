import SlabHeat3D.Mixed44Product
import SlabHeat3D.Mixed44Position
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "vol" => fun n => slabVolume n (m n)
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

theorem mixed44_position (hl : 0<ℓ) (hm : Tendsto m atTop atTop) {d : ℝ} (hd : 0<d) :
    ∃ Q : Shifts44,∀ᶠ n in atTop,RowHSApprox (vol n) (scaledPosition44 (W n) ν (ε n))
      Q.board (max (gapCost44 ν) (leadBound44 ν)) d := by
  obtain ⟨k,b⟩ := ((walk44_small p).eventually_lt_const (half_pos hd)).exists
  obtain ⟨Q,w⟩ := mixed44_paths ν k hm
  refine ⟨Q,?_⟩
  have r := period44_small (flight_coupling_limits a scale).1 ν
  filter_upwards [w,r.eventually_lt_const (half_pos hd),scale.eventually (lt_mem_nhds hl)] with n q t u
  have g : 0<ε n := (a n).lt_of_ne fun e => by simp [←e] at u
  rw [←q]
  refine ⟨(gap_cost44_nonneg p).trans (le_max_left _ _),?_,?_,?_⟩
  · exact fun z => (mixed44_position_frame p (a n) (s n) g z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (coeff_nonneg _))
  · exact fun z => (mixed44_lead p k z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (coeff_nonneg _))
  · exact (period44_paths p (a n) (s n) g k).trans (by linarith)

/-- R14 after (126). The tolerance fixes the translations before either
period grows. Their symbol exchanges the polarizations at every precision. -/
theorem mixed44_exchange (hl : 0<ℓ) (hm : Tendsto m atTop atTop) :
    ∃ K,exchanges44 (fun n => energyPair44 (W n) ν (ε n)) K := by
  let u := forwardCost ν 1+2
  let v := max (gapCost44 ν) (leadBound44 ν)
  let c := u*v*u
  let r := u*(u*(v+u)+u*v)+c
  have ku : 0≤u := by
    have := forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1)
    unfold u
    linarith
  have kv : 0≤v := (gap_cost44_nonneg p).trans (le_max_left _ _)
  have kc : 0≤c := by unfold c; positivity
  have kr : 0≤r := by unfold r; positivity
  refine ⟨c*u,mul_nonneg kc ku,fun d hd => ?_⟩
  let t := d/(r+r+1)
  have ht : 0<t := by unfold t; positivity
  obtain ⟨P,x⟩ := mixed44_root (m:=m) p a s scale ht
  obtain ⟨Q,y⟩ := mixed44_position p a s scale hl hm ht
  let Z := (((P.product Q).product P).product P).neg
  refine ⟨Z.Index × Bool,inferInstance,switchTerms44 Z.mode,switch44_symbol Z.mode,?_⟩
  filter_upwards [x,y] with n f g
  rw [energyPair44_blocks p (a n) (s n)]
  apply widen44 (mixed44_product f g) le_rfl
  change u*(u*(v*t+u*t)+u*v*t)+c*t+(u*(u*(v*t+u*t)+u*v*t)+c*t)≤d
  calc
    _ = (r+r)*t := by unfold r; ring
    _ ≤ (r+r+1)*t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le
    _ = d := mul_div_cancel₀ _ (by positivity : r+r+1≠0)

end
end SlabHeat3D.EulerSum
