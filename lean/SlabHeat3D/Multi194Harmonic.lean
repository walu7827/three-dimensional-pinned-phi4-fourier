import SlabHeat3D.Multi194Lower
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "v₀" => hartreeProfile n M p zero_le_one a s
local notation "W" => Set.Icc (0:ℝ) 1
variable {h R : ℝ}

variable {k : ℕ}
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "ρ" => referenceGibbs U
local notation "T" => Fin k ⊕ Fin k
local notation "Part" => Finpartition (univ : Finset T)
local notation "A₀" => leftLabels (Fin k) (Fin k)

local notation "F₀" => fun (z : T → J) b => rawCumulant ν 1 ε v₀ b z

theorem nonpair_zero194 (q : Part) (hq : q ∈ others194 k k) (z : T → J) :
    rawPart194 p a s q z 0=0 := by
  classical
  obtain ⟨h,t⟩ := mem_filter.mp (show q ∈ (crossingPartitions A₀ univ).filter twoInputs194 from hq)
  have ne : ¬∀ b ∈ q.parts,b.card=2 :=
    fun e => ((blocks194 h le_rfl).mpr ⟨rfl,e⟩) t
  push Not at ne
  obtain ⟨b,hb,c⟩ := ne
  apply prod_eq_zero hb
  rw [rawCumulant,static_law_harmonic]
  exact harmonic_nonpair_zero p zero_le_one a s (fun i => energyLeg 1 (z i))
    b (q.nonempty_of_mem_parts hb) c

theorem pair_slope_zero194 (q : Part) (pairs : ∀ b ∈ q.parts,b.card=2) (z : T → J) :
    firstProduct q.parts (F₀ z) 0=0 := by
  have hz : (0:ℝ) ∈ W := by simp
  apply sum_eq_zero; intro b hb
  apply prod_eq_zero hb
  rw [show addInsertion (0 : Finset T → ℕ) b b=1 by simp [addInsertion],
    iteratedDerivWithin_one]
  obtain ⟨x,hx⟩ := q.nonempty_of_mem_parts hb
  have t := ((inserted_derivatives p zero_le_one a s (fun i => componentSite (z i))
    (fun i w => energyChart 1 w (z i)) (fun _ => raw_component_test _) b hx 0 hz).1).derivWithin
      (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 hz)
  refine t.trans ?_
  dsimp only
  rw [static_law_harmonic]
  have e (i : I) : insertedOnce v₀ ρ (fun j w => energyChart 1 w (z j)) b i=0 :=
    (harmonic_quartic_cumulant p zero_le_one a s (fun j => energyLeg 1 (z j))
      (q.nonempty_of_mem_parts hb) i).trans (if_neg (by rw [pairs b hb]; decide))
  simp only [e,sum_const_zero,mul_zero]

theorem slopes194 (x y : Fin k → J) :
    (∑ q ∈ others194 k k,derivWithin (rawPart194 p a s q (Sum.elim x y)) W 0)=
      ε*harmonicFirstEntry v₀ ρ x y := by
  classical
  have hz : (0:ℝ) ∈ W := by simp
  rw [←raw_first_at_harmonic p zero_le_one a s,
    (twice_along_values (raw_gram_differentiation p zero_le_one a s x y)).1 hz]
  let z := Sum.elim x y
  refine Eq.trans ?_ (sum_subset (show others194 k k ⊆ crossingPartitions A₀ univ from
    filter_subset _ _) (f:=fun q => firstProduct q.parts (F₀ z) 0) ?_)
  · refine sum_congr rfl fun q _ => ?_
    exact (twice_along_values (twice_along_product q.parts (F₀ z)
      (fun b hb => raw_block_derivatives p zero_le_one a s b (q.nonempty_of_mem_parts hb) z))).1 hz
  intro q h no
  have n : ¬twoInputs194 q := fun e => no (mem_filter.mpr ⟨h,e⟩)
  exact pair_slope_zero194 p a s q (((blocks194 h le_rfl).mp n).2) z

end
end SlabHeat3D.EulerSum
