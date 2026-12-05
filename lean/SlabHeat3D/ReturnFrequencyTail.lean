import SlabHeat3D.ReturnTailMeasurable
import SlabHeat3D.ReturnReadDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

def returnTailCost (ν B D L : ℝ) :=
  returnReadFactor ν B*(13*D*(1+L)^(-((1:ℝ)/13)))

theorem return_tail_small (ν B D H : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ L : ℝ in atTop,0≤L ∧ returnTailCost ν B D L*H<r := by
  have t := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/13)).comp
    ((tendsto_const_nhds (x:=(1:ℝ))).add_atTop (tendsto_id (α:=ℝ)))
  have u : Tendsto (fun L => returnTailCost ν B D L*H) atTop (𝓝 0) := by
    simpa only [returnTailCost,Function.comp_apply,id_eq,mul_zero,zero_mul] using
      (((t.const_mul (13*D)).const_mul (returnReadFactor ν B)).mul_const H)
  exact (eventually_ge_atTop 0).and (u.eventually_lt_const hr)

theorem return_frequency_tail (hn : 0<n) {B D L : ℝ} (hb : 0≤B) (d : 0≤D) (p : 0≤L)
    {A : ℝ → Quad} (m : ∀ a b,Measurable (fun η => A η a b))
    (h : ∀ η,ReturnWindow W (A η) (B*n) D) {b : ℝ → ℂ} (ib : Integrable b) :
    let f := fun η => b η*sourceRead ν 1 ε (B*n) (η/n) (cutReturn W (A η) (B*n) L (η/n))
    Integrable f ∧ (∫ η,‖f η‖)≤returnTailCost ν B D L*(∫ η,‖b η‖) := by
  intro f
  have q (η) : ‖f η‖≤returnTailCost ν B D L*‖b η‖ := by
    unfold f
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (return_read_matrix hν he hs hn hb
      (by positivity : 0≤13*D*(1+L)^(-((1:ℝ)/13))) ((h η).2 L p (η/n)) _) (norm_nonneg _)
  have i := ib.norm.const_mul (returnTailCost ν B D L)
  have j : Integrable f := i.mono' (ib.aestronglyMeasurable.mul
    (return_tail_measurable hν he hs m (B*n) L).aestronglyMeasurable) (ae_of_all _ q)
  exact ⟨j,(integral_mono j.norm i q).trans_eq (integral_const_mul _ _)⟩

theorem short_return_bound (hn : 0<n) {B D L H r : ℝ} (hb : 0≤B) (d : 0≤D) (p : 0≤L)
    {A : ℝ → Quad} (m : ∀ a b,Measurable (fun η => A η a b))
    (h : ∀ η,ReturnWindow W (A η) (B*n) D) {b : ℝ → ℂ} (ib : Integrable b)
    (mass : (∫ η,‖b η‖)≤H) (tail : returnTailCost ν B D L*H<r/2)
    (i : Integrable (fourthSourceError W ν ε B A b))
    (s : (∫ η,‖fourthSourceError W ν ε B A b η‖)<r/2) :
    Integrable (shortReturnError W ν ε B L A b) ∧
      (∫ η,‖shortReturnError W ν ε B L A b η‖)<r := by
  obtain ⟨j,v⟩ := return_frequency_tail hν he hs hn hb d p m h ib
  have a : 0≤returnTailCost ν B D L :=
    mul_nonneg (return_read_factor_nonneg _ _) (by positivity)
  have u := v.trans (mul_le_mul_of_nonneg_left mass a)
  have w := i.add j
  rw [funext (return_error_split hν he hs hn hb p A b)]
  refine ⟨w,lt_of_le_of_lt (integral_mono w.norm (i.norm.add j.norm)
    (fun η => norm_add_le _ _)) ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i.norm j.norm]
  exact (add_lt_add s (lt_of_le_of_lt u tail)).trans_eq (add_halves r)

end
end SlabHeat3D
