import SlabHeat3D.Double148Middle
import SlabHeat3D.VertexComparison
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
local notation "Ph" => Phase n M
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def cumulant148 (V : Root) (μ : Measure Ph) (u : Four) : ℂ :=
  jointCumulant μ (fun i x => energyChart V x (u i)) univ

/-- The first contracted leg is a copy of q_l. Keep the remaining
three component labels separate even when two sites coincide. -/
def anchored148 (μ : Measure Ph) (b : Fin 3 → Bool) (l : S) (z : Fin 3 → S) :=
  cumulant148 1 μ (Fin.cons (.inl l) (componentAssignments (Fin 3) (b,z)))

def weightCost148 (ν : ℝ) := summedRankCost ν 1 (max 4 (1+6*(1/ν^2))) 5

include p a s in
/-- R17 §3. Take the bound uniformly in l before summing all three
relative displacements. The harmonic endpoint vanishes at rank four. -/
theorem anchored148_bound (b : Fin 3 → Bool) :
    WeightBound (anchored148 (n:=n) (M:=M) G b) (ε*weightCost148 ν) := by
  let u := fun (l : S) (z : Fin 3 → S) =>
    slotCons (Sum.inl l : J) (componentAssignments (Fin 3) (b,z))
  let loc := fun l z i => componentSite (u l z i)
  let F := fun l z i (x : Ph) => energyChart 1 x (u l z i)
  have fixed : ∀ l z,loc l z 0=l := by intros; rfl
  have free : ∀ l z k,loc l z (Fin.succEmb 3 k)=z k := by
    intro l z k
    change componentSite (slotCons (.inl l) (componentAssignments (Fin 3) (b,z)) k.succ)=_
    rw [slotCons,Fin.cons_succ]
    exact component_assignment_site b z k
  have t := cumulant_offset_difference p zero_le_one a s (by norm_num : (0:ℝ)≤4)
    univ 0 (Fin.succEmb 3) (mem_univ _) (by decide) loc fixed free F
    (fun l z i => raw_component_test (u l z i))
  have zero (l z) : jointCumulant H (F l z) univ=0 :=
    harmonic_nonpair_zero p zero_le_one a s (fun i => energyLeg 1 (u l z i))
      univ Finset.univ_nonempty (by decide)
  simp only [zero,sub_zero,card_univ,Fintype.card_fin] at t
  exact t

end
end SlabHeat3D.EulerSum
