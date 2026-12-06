import SlabHeat3D.Parts152Limit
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
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

/-- Choose the second leg from the complement of the first, retain
only increasing pairs, and leave the other two labels in order. -/
def labels152 := (univ : Finset (Fin 4 × Fin 3)).filter fun j => j.1<pairedTail j.1 j.2

theorem labels152_card : labels152.card=6 := by decide

def collect152 {X : Type} [AddCommMonoid X] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X) :=
  ∑ j ∈ labels152,f j.1 (pairedTail j.1 j.2)
    (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1))

local notation "Family" => Fin 4 → Fin 4 → Fin 4 → Fin 4 → Mat

theorem collect152_bound (F : Family) {d : ℝ} (h : ∀ v w y z,PairBound (F v w y z) d) :
    PairBound (collect152 F) (6*d) := by
  let f := fun j : Fin 4 × Fin 3 => F j.1 (pairedTail j.1 j.2)
    (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1))
  have t (s : Finset (Fin 4 × Fin 3)) : PairBound (∑ j ∈ s,f j) (s.card*d) := by
    induction s using Finset.induction_on with
    | empty => intro x y; simp [cPair]
    | @insert j s e ih =>
      rw [sum_insert e,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ d]
      exact return_pair_add (h _ _ _ _) ih
  simpa only [labels152_card,Nat.cast_ofNat] using t labels152

omit [NeZero M] in
theorem odd152_collect (F : Family) :
    odd152 (collect152 F)=collect152 (fun v w y z => odd152 (F v w y z)) := by
  ext i j
  simp only [odd152,collect152,of_apply,packetOdd,packetSym,Matrix.sum_apply,
    sum_add_distrib,sum_neg_distrib,←sum_div]

theorem generator152_collect (W : Root) (F : Family) :
    generator152 W (collect152 F)=collect152 (fun v w y z => generator152 W (F v w y z)) := by
  simp only [generator152,collect152,Finset.mul_sum,Finset.sum_mul,sum_add_distrib]

/-- R17 (152) on all six same-site pairs. Each summand of pair152
already contains both orders of the true energy contraction. -/
theorem r17_152_same (hp : 0<ε) (A : Mat) {L T : ℝ} (u : L≤T) (ξ : ℝ) :
    let Q := odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ)
    let E := odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ)
    odd152 (collect152 fun v w y z => pair152 U (gibbs n M ν 1 ε) A v w y z L T ξ)=
      generator152 U Q+((ξ:ℂ)*Complex.I) • Q+E := by
  dsimp only
  rw [odd152_collect,odd152_collect,odd152_collect,generator152_collect]
  simp only [collect152,r17_152_odd p a s hp A _ _ _ _ u ξ,sum_add_distrib,smul_sum]

end
end SlabHeat3D.EulerSum
