import SlabHeat3D.RawCumulantBlock

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

local notation "J" => SlabCoord I
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
variable (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ W 1)
local notation "v" => hartreeProfile n M hν hg he hs

/-- A single mixed block on labelled legs in the original q,p coordinates.
The two label types are both nonempty. Repeated physical indices are allowed. -/
def mixedCumulant (ν g ε : ℝ) (c : Conf) (a : α → J) (d : β → J) :=
  rawCumulant ν g ε c Finset.univ (Sum.elim a d)

include hh in
/-- R21 §2 step 3, the absolute row and column sums of one mixed
cumulant block and both of its interpolation derivatives. No volume
factor is paid for fixed coordinates on either side. -/
theorem mixed_cumulant_rows_columns :
    let r := Fintype.card α+Fintype.card β
    (∀ a : α → J,rawBlockSums ν g ε h r
      (fun d : β → J => mixedCumulant ν g ε v a d)) ∧
    (∀ d : β → J,rawBlockSums ν g ε h r
      (fun a : α → J => mixedCumulant ν g ε v a d)) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨j⟩ := ‹Nonempty β›
  have r : (Finset.univ : Finset (α ⊕ β)).card=Fintype.card α+Fintype.card β := by simp
  dsimp only
  rw [←r]
  constructor
  · intro a
    exact raw_block_sums hν hg he hs hh Finset.univ (Finset.mem_univ (Sum.inl i))
      (Finset.mem_univ (Sum.inr j)) (by simp) (fun d => Sum.elim a d) (a i) (fun _ => rfl)
      (fun _ _ eq => funext fun k => eq (.inr k) (Finset.mem_univ _))
  · intro d
    exact raw_block_sums hν hg he hs hh Finset.univ (Finset.mem_univ (Sum.inr j))
      (Finset.mem_univ (Sum.inl i)) (by simp) (fun a => Sum.elim a d) (d j) (fun _ => rfl)
      (fun _ _ eq => funext fun k => eq (.inl k) (Finset.mem_univ _))

end
end SlabHeat3D
