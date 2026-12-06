import SlabHeat3D.RawGramGrowth
import SlabHeat3D.AbsoluteRows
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

include hh

/-- R21 §2 step 3, undifferentiated Gram between two orders in the
original q,p coordinates. The norm on both arrays is the ordinary
Hilbert tensor norm. No symmetry or distinct-site condition is needed. -/
theorem raw_gram_operator {L : ℕ} (ha : Fintype.card α≤L) (hd : Fintype.card β≤L)
    (x : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d : β → J,rawAppellGram μ a d*x d)^2)≤
      Real.exp (rawGramExponent ν g*((L:ℝ)+1)^2)^2*∑ d,x d^2 := by
  obtain ⟨row,col⟩ := raw_appell_rows_columns (α:=α) (β:=β) (n:=n) (M:=M) hν hg he hs hh
  have b := raw_gram_growth hν hg
    (show Fintype.card α+Fintype.card β≤2*L by omega)
  exact absolute_rows_operator _ (Real.exp_pos _).le
    (fun a => (row a).trans b) (fun d => (col d).trans b) x

end
end SlabHeat3D
