import SlabHeat3D.ForceStaticLabels
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

def forceStaticCost (ν : ℝ) :=
  |(summedRankBase ν 1 (max (forceLabelCost ν) (1+6*(1/ν^2)))*(3:ℝ)^13)^3|

/-- R7 (58) as used by R10 (84). Pin either label, sum the
other one and the inserted quartic at the same interpolation time,
then integrate the derivative. Coincident sites are included. -/
theorem force_static_sum (b : Bool) (i : I) :
    let loc := fun (j : I) (a : Bool) => if a=b then i else j
    (∑ j : I,|forceStaticDifference W C ν ε (loc j true) (loc j false)|)≤ε*forceStaticCost ν := by
  intro loc
  let f := fun j t => jointCumulant (staticLaw ν 1 ε C t) (forceStaticLabels C (loc j)) univ
  let T := Icc (0:ℝ) 1
  have d (j) (t) (ht : t ∈ T) : HasDerivWithinAt (f j) (derivWithin (f j) T t) T t := by
    have h := hartree_cumulant_variations hν unitSpring he hs univ
      (univ_nonempty (α:=Bool)) (forceStaticLabels C (loc j))
      (fun a => (force_static_test hν he hs (loc j) a).growth)
    exact (h.2.2 t ht).1.differentiableWithinAt.hasDerivWithinAt
  have k (t) (ht : t ∈ T) : (∑ j,|derivWithin (f j) T t|)≤ε*forceStaticCost ν := by
    let u : Unit ↪ Bool := ⟨fun _ => !b,fun _ _ _ => Subsingleton.elim _ _⟩
    have l : (univ : Finset Bool).erase b=univ.map u := by
      ext a
      cases b <;> cases a <;> simp [u]
    have h := static_pinned_variations hν unitSpring he hs ht
      (by unfold forceLabelCost; positivity : 0≤forceLabelCost ν)
      univ b u l (mem_univ _) i (fun z => loc (z ()))
      (fun z => by simp [loc]) (fun z j => by cases j; cases b <;> simp [loc,u])
      (fun z => forceStaticLabels C (loc (z ())))
      (fun z => force_static_test hν he hs (loc (z ()))) (mem_univ (!b)) (by cases b <;> decide)
    rw [←Equiv.sum_comp (Equiv.funUnique Unit I)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) he)
    simpa only [card_univ,Fintype.card_bool,show 2+1=(3:ℕ) from rfl,Nat.cast_ofNat]
      using h.2.1
  have h := row_increment f (fun j t => derivWithin (f j) T t) d k (h:=1) (by simp)
  have a (j) : f j 1-f j 0=forceStaticDifference W C ν ε (loc j true) (loc j false) :=
    force_static_endpoints hν he hs (loc j)
  simpa only [a,mul_one] using h

theorem force_static_operator :
    ArrayOperatorBound (forceStaticDifference W C ν ε) (ε*forceStaticCost ν) := by
  have p : 0≤forceStaticCost ν := abs_nonneg _
  apply absolute_rows_operator _ (mul_nonneg he p)
  · intro i
    simpa using force_static_sum hν he hs true i
  · intro j
    simpa using force_static_sum hν he hs false j

end
end SlabHeat3D
