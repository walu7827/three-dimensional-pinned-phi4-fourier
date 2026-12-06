import SlabHeat3D.Pair218Mark
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "Y" => ComplexSlots J (k+3)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval

open Classical Fin.CommRing
open private layer_sum197 from SlabHeat3D.Return197Discard

/-- Raising multiplicity from (216), permutation average and the 3 in (194).
The sign and coupling are kept outside. -/
def pairFactor218 (k : ℕ) := (3:ℂ)*(((k:ℂ)+1)*permWeight197 k)

def part218 (U : Mat) (d : ℕ) (q : Equiv.Perm (Fin (d+3)) → LegPair (d+3) → Prop)
    [∀ e,DecidablePred (fun σ => q σ e)] :
    ComplexSlots J (d+3) →L[ℝ] ComplexSlots J (d+3) :=
  (pairFactor218 d • ∑ e : LegPair (d+3),∑ σ ∈ univ.filter (fun σ => q σ e),
    (markMap196 U e).comp (permMap196 σ)).toContinuousLinearMap.restrictScalars ℝ

theorem part_apply218 (U : Mat) (q : Pm → LegPair (k+3) → Prop)
    [∀ e,DecidablePred (fun σ => q σ e)] (y : Y) :
    part218 U k q y=pairFactor218 k • ∑ e : LegPair (k+3),
      ∑ σ ∈ univ.filter (fun σ => q σ e),markMap196 U e (permMap196 σ y) := by
  change pairFactor218 k • (∑ e : LegPair (k+3),∑ σ ∈ univ.filter (fun σ => q σ e),
    (markMap196 U e).comp (permMap196 σ)) y=_
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]

theorem split_pair218 (U : Mat) (y : Y) :
    same218 U k (((k:ℂ)+1) • symSlots y)=
      part218 U k latest196 y+part218 U k (fun σ e => ¬latest196 σ e) y := by
  change (3:ℂ) • (∑ e : LegPair (k+3),markMap196 U e)
    (((k:ℂ)+1) • (permWeight197 k • ∑ σ : Pm,permMap196 σ y))=_
  rw [part_apply218,part_apply218,←smul_add,←sum_add_distrib,LinearMap.sum_apply]
  simp only [map_smul,map_sum,←Finset.smul_sum,smul_smul,pairFactor218]
  congr 1
  apply sum_congr rfl
  intro e _
  exact (sum_filter_add_sum_filter_not univ (fun σ => latest196 σ e) (fun σ => markMap196 U e (permMap196 σ y))).symm

def oldPairCost218 (ν : ℝ) (k : ℕ) := ‖pairFactor218 k‖*
  ∑ e : LegPair (k+3),∑ _σ ∈ univ.filter (fun σ => ¬latest196 σ e),(1+1/ν)^2*2

theorem old_bound218 (y : Y) {D : ℝ}
    (q : ∀ e : MarkLayout (k+3) (k+1),(∃ j : Fin 2,3≤(e (.inl j)).val) →
      ∀ c,size193 (rows193 n M (0,0,0)) W 0 e c y≤D) :
    layerSize (part218 W k (fun σ e => ¬latest196 σ e) y)≤oldPairCost218 ν k*D := by
  rw [part_apply218,smul_layer_size,oldPairCost218,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (layer_sum197 _ _).trans (sum_le_sum fun e _ => ?_)
  rw [Finset.sum_mul]
  refine (layer_sum197 _ _).trans (sum_le_sum fun σ h => ?_)
  have old := (mem_filter.mp h).2
  change ¬latest196 σ e at old
  unfold latest196 at old
  push Not at old
  exact mark_size218 p a s σ e y (q _ old)

end
end SlabHeat3D.EulerSum
