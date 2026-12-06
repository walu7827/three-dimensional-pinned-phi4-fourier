import SlabHeat3D.RawGramTaylor
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
local notation "W" => Set.Icc (0:ℝ) 1
local notation "G" => fun (a : α → J) (d : β → J) (t : ℝ) =>
  rawAppellGram (staticLaw ν g ε v t) a d

local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U

/-- R20 following (174), before evaluating the harmonic cumulants.
Mark one crossing block and insert the actual quartic perturbation.
The sign is the sign of the logarithmic Gibbs derivative. -/
def harmonicFirstEntry (c : Field n M) (m : Measure (Phase n M)) (a : α → J) (d : β → J) :=
  let f := fun i x => energyChart 1 x (Sum.elim a d i)
  ∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,∑ b ∈ p.parts,
    (∏ q ∈ p.parts.erase b,jointCumulant m f q)*(-∑ i,insertedOnce c m f b i)

theorem raw_first_at_harmonic (a : α → J) (d : β → J) :
    derivWithin (G a d) W 0=ε*harmonicFirstEntry v ρ a d := by
  let z := Sum.elim a d
  let f := fun i x => energyChart 1 x (z i)
  let m := fun b => rawCumulant ν g ε v b z
  have hz : (0:ℝ) ∈ W := by simp
  have k := (twice_along_values (raw_gram_differentiation hν hg he hs a d)).1 hz
  rw [k,harmonicFirstEntry]
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [firstProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts hb
  have t := inserted_derivatives hν hg he hs (fun i => componentSite (z i)) f
    (fun _ => raw_component_test _) b hx
  have e : derivWithin (m b) W 0= -ε*∑ i,insertedOnce v ρ f b i := by
    have u := (t 0 hz).1.derivWithin (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 hz)
    dsimp only at u
    rw [static_law_harmonic] at u
    exact u
  have y : (∏ q ∈ p.parts.erase b,iteratedDerivWithin (addInsertion 0 b q) (m q) W 0)=
      ∏ q ∈ p.parts.erase b,jointCumulant ρ f q := by
    apply Finset.prod_congr rfl
    intro q hq
    simp only [addInsertion,Pi.zero_apply,if_neg (Finset.mem_erase.mp hq).1,Nat.add_zero,
      iteratedDerivWithin_zero,m,rawCumulant,static_law_harmonic,f]
  change variedProduct p.parts m (addInsertion 0 b) 0=
    ε*((∏ q ∈ p.parts.erase b,jointCumulant ρ f q)*(-∑ i,insertedOnce v ρ f b i))
  rw [variedProduct,←Finset.prod_erase_mul _ _ hb,y,
    show addInsertion (0 : Finset (α ⊕ β) → ℕ) b b=1 by simp [addInsertion],
    iteratedDerivWithin_one,e]
  ring

/-- Exact first coefficient and the uniform remainder, including
zero coupling. Evaluation of the marked cumulants is a later step. -/
theorem raw_harmonic_expansion {L : ℕ} (ha : Fintype.card α≤L) (hd : Fintype.card β≤L) :
    ArrayOperatorBound (fun (a : α → J) (d : β → J) =>
      rawAppellGram (gibbs n M ν g ε) a d-rawAppellGram ρ a d-ε*harmonicFirstEntry v ρ a d)
      (ε^2*Real.exp (variationExponent ν g*((L:ℝ)+1)^2)) := by
  have e := (raw_gram_taylor (n:=n) (M:=M) hν hg he hs ha hd).2
  simp_rw [raw_first_at_harmonic hν hg he hs] at e
  exact e

theorem raw_harmonic_first_bound (hp : 0<ε) {L : ℕ}
    (ha : Fintype.card α≤L) (hd : Fintype.card β≤L) :
    ArrayOperatorBound (fun (a : α → J) (d : β → J) => harmonicFirstEntry v ρ a d)
      (Real.exp (variationExponent ν g*((L:ℝ)+1)^2)) := by
  have e := (raw_gram_scaled_taylor (n:=n) (M:=M) hν hg he hs ha hd hp).1
  simpa only [raw_first_at_harmonic hν hg he hs,mul_div_cancel_left₀ _ hp.ne'] using e

end
end SlabHeat3D
