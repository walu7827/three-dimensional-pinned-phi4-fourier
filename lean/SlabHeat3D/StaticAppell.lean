import SlabHeat3D.AppellLabels
import SlabHeat3D.RawCumulantBlock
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

variable {α : Type*} [DecidableEq α] (c : Field n M) (hc : ∀ i,0≤c i)
    (F : α → Phase n M → ℝ) (hf : ∀ i,Function.HasTemperateGrowth (F i))
local notation "ρ" => staticLaw ν g ε c h
include hν hg he hc hh hf

theorem static_appell_centered {s : Finset α} (hpos : s.Nonempty) :
    Integrable (appellCoefficient ρ F s) ρ ∧ (∫ x,appellCoefficient ρ F s x ∂ρ)=0 := by
  letI := static_probability hν hg he c hc hh
  exact appell_centered ρ F
    (fun b => static_integrable hν hg he c hc hh (label_product_growth hf b)) hpos

theorem static_appell_gram (A s : Finset α) :
    Integrable (fun x => appellCoefficient ρ F (s ∩ A) x*appellCoefficient ρ F (s\A) x) ρ ∧
    (∫ x,appellCoefficient ρ F (s ∩ A) x*appellCoefficient ρ F (s\A) x ∂ρ)=
      ∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,jointCumulant ρ F b := by
  letI := static_probability hν hg he c hc hh
  exact appell_gram_expansion ρ F
    (fun b => static_integrable hν hg he c hc hh (label_product_growth hf b)) A s

end
end SlabHeat3D
