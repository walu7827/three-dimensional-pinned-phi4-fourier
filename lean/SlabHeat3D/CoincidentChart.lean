import SlabHeat3D.CoincidentBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Ph" => Phase n M
open Matrix
local notation "Δ" => gap149 U ν ε

local notation "Leg" => Ph →L[ℝ] ℝ
local notation "cum" => (fun F : Fin 4 → Leg => jointCumulant G (fun i x => F i x) univ)

include p a in
private theorem mark149 (F : Fin 4 → Leg) (Y : J → Fin 4 → Leg)
    (i : Fin 4) (c : J → ℝ) (v : ∀ x,F i x=∑ j,c j*Y j i x)
    (away : ∀ r,r≠i → ∀ j,F r=Y j r) :
    cum F=∑ j,c j*cum (Y j) := by
  let m := labelMoment G (fun i x => F i x)
  let g := fun j => labelMoment G (fun i x => Y j i x)
  have u : SplitsLabel i c m g :=
    split_label_moment _ _ v (fun r h j => by simp only [away r h j]) G
      (fun j b => (physical_temperate_integrable p zero_le_one a (linear_label_growth (Y j) b)).1)
  have w : SplitsLabel i c (markMoment i m) (fun j => markMoment i (g j)) := by
    constructor
    · intro b h
      simp only [markMoment,if_pos h,one_mul,u.1 b h]
    · intro b h j
      simp [markMoment,h]
  have z := (split_subset_product w (split_reciprocal_moment u)).1 univ (Finset.mem_univ i)
  simp only [marked_cumulant _ (Finset.mem_univ i)] at z
  exact z

/-- The three e_l factors from (130) act on three separate energy
indices of the connected part of inside148. The fourth index is b. -/
def energyBlock149 (W : Root) (μ : Measure Ph) (l : S) (b : J) :=
  ∑ z : Fin 3 → J,(∏ r,energyPositionRow W⁻¹ l (z r))*
    jointCumulant μ (fun r x => energyChart W x (slotCons b z r)) univ

theorem energy149_three (l : S) (b : J) :
    energyBlock149 U G l b=cum (slotCons (energyLeg U b) (fun _ => siteLeg l)) := by
  let F := fun (t : Fin 3 → Option J) =>
    slotCons (energyLeg U b) (fun i => (t i).elim (siteLeg l) (energyLeg U))
  have z := energy_position_read U U⁻¹ (physical_energy_root_inverse p zero_le_one a s).1 l
  suffices e : ExpandsSlots (fun _ : Fin 3 => energyPositionRow U⁻¹ l) (fun t => cum (F t)) by
    refine Eq.trans ?_ (expand_slots _ _ e).symm
    refine sum_congr rfl fun y _ => congrArg (_ * ·) ?_
    apply congrArg (fun f => jointCumulant G f univ)
    funext i x
    cases i using Fin.cases <;> simp [F,slotCons] <;> rfl
  intro i t u h g w
  apply mark149 p a (F t) (fun j => F (u j)) i.succ
  · intro x
    simp only [F,slotCons,Fin.cons_succ,h,g,Option.elim_none,Option.elim_some,site_leg_apply]
    exact (z x).symm
  · intro r hr j
    cases r using Fin.cases with
    | zero => simp [F,slotCons]
    | succ r =>
      have ne : r≠i := fun k => hr (congrArg Fin.succ k)
      simp [F,slotCons,w r ne j]

theorem energy149_four (hp : 0<ε) (l : S) (b : J) :
    energyBlock149 U G l b=∑ d,chartEntry U b d*block149 K Δ ε l d := by
  rw [energy149_three p a s]
  let Y : J → Fin 4 → Leg := fun d => slotCons (energyLeg (1 : Root) d) (fun _ => siteLeg l)
  have h := mark149 p a (slotCons (energyLeg U b) (fun _ => siteLeg l)) Y 0 (chartEntry U b)
    (fun x => by simp only [Y,slotCons,Fin.cons_zero]; exact energy_chart_sum U x b)
    (fun r hr d => by cases r using Fin.cases <;> simp_all [Y,slotCons])
  refine h.trans (sum_congr rfl fun d _ => congrArg (_ * ·) ?_)
  apply r17_149_cumulant p a s hp (by decide) (Finset.mem_univ (0 : Fin 4)) (Y d) l d
  · intro r _ hr x
    cases r using Fin.cases <;> simp_all [Y,slotCons,site_leg_apply]
  · intro x
    simp [Y,slotCons]

end
end SlabHeat3D.EulerSum
