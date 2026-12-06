import SlabHeat3D.ReturnFrequencyTail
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
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

/-- The left side of (115) and the surviving short integral, with
the very same source, phase and density in both terms. -/
def ShortReturnApprox (U : Root) (ν ε B L : ℝ) (A : ℝ → Quad) (b : ℝ → ℂ) (r : ℝ) : Prop :=
  let T := B*n
  let full := fun η => b η*sourceRead ν 1 ε T (η/n)
    (fourthWick U (fullReturnHessian U (A η) T (η/n)))
  let short := fun η => b η*sourceRead ν 1 ε T (η/n)
    (cutReturn U (A η) (min L T) 0 (η/n))
  Integrable full ∧ Integrable short ∧ (∫ η,‖full η-short η‖)<r ∧
    ‖(∫ η,full η)-(∫ η,short η)‖<r

theorem short_return_integral (hn : 0<n) {B D L H r : ℝ} (hb : 0≤B) (d : 0≤D) (p : 0≤L)
    {A : ℝ → Quad} (m : ∀ a b,Measurable (fun η => A η a b))
    (h : ∀ η,ReturnWindow W (A η) (B*n) D) {b : ℝ → ℂ} (ib : Integrable b)
    (mass : (∫ η,‖b η‖)≤H) (tail : returnTailCost ν B D L*H<r/2)
    (i : Integrable (fourthSourceError W ν ε B A b))
    (s : (∫ η,‖fourthSourceError W ν ε B A b η‖)<r/2) :
    ShortReturnApprox W ν ε B L A b r := by
  unfold ShortReturnApprox
  intro T full short
  have u := (return_frequency_tail hν he hs hn hb d le_rfl m h ib).1
  obtain ⟨j,v⟩ := short_return_bound hν he hs hn hb d p m h ib mass tail i s
  have e : shortReturnError W ν ε B L A b=full-short := by
    funext η
    exact mul_sub _ _ _
  have f : Integrable full := by
    convert i.add u using 1
    funext η
    simp only [full,T,Pi.add_apply,fourthSourceError,cutReturn,mul_sub,sub_add_cancel]
  rw [e] at j v
  have g : Integrable short := by simpa only [sub_sub_cancel] using f.sub j
  refine ⟨f,g,v,?_⟩
  rw [←integral_sub f g]
  exact lt_of_le_of_lt (norm_integral_le_integral_norm _) v

end
end SlabHeat3D
