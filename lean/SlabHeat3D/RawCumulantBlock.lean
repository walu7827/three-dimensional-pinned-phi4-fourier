import SlabHeat3D.SlotCumulantBounds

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

open scoped NNReal
local notation "J" => SlabCoord I
variable {α δ : Type*} [DecidableEq α] [Fintype δ]
variable (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ W 1)
local notation "v" => hartreeProfile n M hν hg he hs

/-- One block before the change to energy coordinates. A label on
either side can be fixed. Other fixed labels only restrict the sum. -/
def rawCumulant (ν g ε : ℝ) (c : Conf) (s : Finset α) (z : α → J) (t : ℝ) :=
  jointCumulant (staticLaw ν g ε c t) (fun i x => energyChart 1 x (z i)) s

def componentRankCost (ν g D : ℝ) (r : ℕ) :=
  (2*summedRankBase ν g D*(r:ℝ)^13)^r

def rawBlockSums (ν g ε h : ℝ) (r : ℕ) (f : δ → ℝ → ℝ) : Prop :=
  let E := max 4 (1+6*(1/ν^2))
  (∑ j,|f j h|)≤componentRankCost ν g 4 r ∧
  (∑ j,|derivWithin (f j) (W 1) h|)≤ε*componentRankCost ν g E (r+1) ∧
  (∑ j,|iteratedDerivWithin 2 (f j) (W 1) h|)≤ε^2*componentRankCost ν g E (r+2)

private theorem sum_restrict {B : Type*} [Fintype B] (e : δ ↪ B) (f : B → ℝ) :
    (∑ j,|f (e j)|)≤∑ z,|f z| := by
  rw [←Finset.sum_map (Finset.univ : Finset δ) e (fun z => |f z|)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

include hh in
theorem raw_block_sums (s : Finset α) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y)
    (a : δ → α → J) (p : J) (fixed : ∀ j,a j x=p)
    (sep : ∀ j k,(∀ i ∈ s,a j i=a k i) → j=k) :
    rawBlockSums ν g ε h s.card (fun j => rawCumulant ν g ε v s (a j)) := by
  classical
  let B := ↥(s.erase x)
  let e : B ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have labels : s.erase x=Finset.univ.map e := by
    ext i
    rw [Finset.mem_map]
    exact ⟨fun hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩,fun ⟨j,_,hj⟩ => hj ▸ j.property⟩
  let enc : δ ↪ (B → J) :=
    ⟨fun j i => a j i,by
      intro j k eq
      apply sep j k
      intro i hi
      by_cases q : i=x
      · rw [q,fixed,fixed]
      · exact congrFun eq ⟨i,Finset.mem_erase.mpr ⟨q,hi⟩⟩⟩
  let fill := fun (z : B → J) (i : α) =>
    if h : ∃ j,enc j=z then a h.choose i
    else if hi : i ∈ s.erase x then z ⟨i,hi⟩ else p
  have hit (j : δ) : fill (enc j)=a j := by
    have t : ∃ k,enc k=enc j := ⟨j,rfl⟩
    funext i
    simp only [fill,dif_pos t,enc.injective t.choose_spec]
  have first (z : B → J) : fill z x=p := by
    unfold fill
    split
    · exact fixed _
    · simp
  have rest (z : B → J) (i : B) : fill z (e i)=z i := by
    unfold fill
    split
    · rename_i h
      exact congrFun h.choose_spec i
    · exact dif_pos i.property
  obtain ⟨u,d,k⟩ := slot_cumulant_variations hν hg he hs hh (by norm_num : (0:ℝ)≤4)
    s x e labels hx (componentSite p) (fun z i => componentSite (fill z i))
    (fun z => congrArg componentSite (first z)) (fun z i => congrArg componentSite (rest z i))
    (fun z i w => energyChart 1 w (fill z i)) (fun _ _ => raw_component_test _) hy hne
  let f := fun z => rawCumulant ν g ε v s (fill z)
  have eq (j : δ) : rawCumulant ν g ε v s (a j)=f (enc j) := by simp only [f,hit]
  simp_rw [eq]
  exact ⟨(sum_restrict enc (fun z => f z h)).trans u,
    (sum_restrict enc (fun z => derivWithin (f z) (W 1) h)).trans d,
    (sum_restrict enc (fun z => iteratedDerivWithin 2 (f z) (W 1) h)).trans k⟩

end
end SlabHeat3D
