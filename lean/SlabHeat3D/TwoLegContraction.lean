import SlabHeat3D.TwoPairSlope
import SlabHeat3D.PairLegLayout
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

local notation "W" => Set.Icc (0:ℝ) 1
local notation "μ" => staticLaw ν g ε v
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin k)
local notation "Q" => topColumns J k
local notation "Pairs" => Finset.powersetCard 2 (univ : Finset (Fin k))

/-- Matrix of R20's D on the two chosen legs. Each factor is a
coordinate of the same decoded site vector. -/
def twoLegKernel (B : Matrix I I ℝ) (s : LegPair k) (a : Fin k → J) (b : Fin 2 → J) :=
  let p := s.val.orderEmbOfFin (leg_pair_card s)
  ∑ i : I,(chartEntry B (.inl i) (a (p 0))*chartEntry B (.inl i) (a (p 1)))*
    (chartEntry B (.inl i) (b 0)*chartEntry B (.inl i) (b 1))

def twoLegReal (B : Matrix I I ℝ) (s : LegPair k) (K : SlotArray J k) (a : Fin k → J) :=
  ∑ b,twoLegKernel B s a b*K (fillLegs s b (a ∘ restLegs s))

def twoLegAction (B : Matrix I I ℝ) (s : LegPair k) (K : (Fin k → J) → ℂ) (a : Fin k → J) :=
  ∑ b,(twoLegKernel B s a b:ℂ)*K (fillLegs s b (a ∘ restLegs s))

omit [NeZero M] in
theorem site_product_pair (B : Matrix I I ℝ) (i : I) (a : Fin k → J) (s : LegPair k) :
    siteProduct B i a s.val=
      ∏ j : Fin 2,chartEntry B (.inl i) (a (s.val.orderEmbOfFin (leg_pair_card s) j)) := by
  have e := prod_map univ (s.val.orderEmbOfFin (leg_pair_card s)).toEmbedding
    (fun j => chartEntry B (.inl i) (a j))
  rw [map_orderEmbOfFin_univ] at e
  exact e

theorem outside_pair_appell (a : Fin k → J) (s : LegPair k) (x : Ph) :
    energyAppell U ρ (a ∘ outsideLegs s.val) x=energyAppell U ρ (a ∘ restLegs s) x := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have u := appell_map ρ (Y ∘ a) (outsideLegs s.val) univ x
  have t := appell_map ρ (Y ∘ a) (restLegs s) univ x
  rw [outside_legs_map] at u
  rw [rest_legs_map] at t
  exact u.symm.trans t

theorem two_pair_fill (s t : LegPair k) (a : Fin k → J) (b : Fin 2 → J) (d : Fin (k-2) → J) :
    twoPairEntry hν hg he hs a (fillLegs t b d) s.val t.val=
      energyAppellGram U ρ (a ∘ restLegs s) d*((-6:ℝ)*twoLegKernel U⁻¹ s a b) := by
  simp only [twoPairEntry,energyAppellGram,outside_pair_appell,fill_rest,
    site_product_pair,fill_chosen,Fin.prod_univ_two,twoLegKernel]

/-- For fixed chosen pairs, summing over all remaining labels pays
exactly (k-2)!, independently of the choice on the input side. -/
theorem two_pair_row (s t : LegPair k) (a : Fin k → J) (K : SlotArray J k) (hk : SlotSymmetric K) :
    (∑ d,twoPairEntry hν hg he hs a d s.val t.val*K d)=
      (-6:ℝ)*((k-2).factorial:ℝ)*twoLegReal U⁻¹ s K a := by
  rw [sum_fill_legs t,twoLegReal,mul_sum]
  apply sum_congr rfl
  intro b _
  simp_rw [two_pair_fill,symmetric_fill s t K hk]
  have e := harmonic_factorial_row hν hg he hs (a ∘ restLegs s)
    (fun d => K (fillLegs s b d)) (symmetric_remaining s K hk b)
  simp_rw [fun x y z : ℝ => show x*((-6)*y)*z=(-6)*y*(x*z) by ring,←mul_sum]
  rw [e]
  ring

end
end SlabHeat3D
