import SlabHeat3D.EnergyChartMatrix
import SlabHeat3D.AppellLinearity
import SlabHeat3D.RawAppellGram
import SlabHeat3D.ArraySandwich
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
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}

def energyAppell (B : Matrix I I ℝ) (ρ : Measure (Phase n M)) (a : Fin k → J) :=
  appellCoefficient ρ (fun i x => energyChart B x (a i)) Finset.univ

def energyAppellGram (B : Matrix I I ℝ) (ρ : Measure (Phase n M))
    (a : Fin k → J) (d : Fin l → J) :=
  ∫ x,energyAppell B ρ a x*energyAppell B ρ d x ∂ρ

include hh in
/-- R20 uses the same normalized generating coefficients in the
energy chart. Expand every labelled occurrence, including those in
the reciprocal of the moment series. -/
theorem energy_appell_change (B : Matrix I I ℝ) (a : Fin k → J) (x : Phase n M) :
    energyAppell B μ a x=∑ b,tensorEntry (chartEntry B) a b*rawAppell μ b x := by
  let F := fun (t : Fin k → Option J) (i : Fin k) (y : Phase n M) =>
    (t i).elim (energyChart B y (a i)) (energyChart 1 y)
  have tg (t : Fin k → Option J) (i : Fin k) : Function.HasTemperateGrowth (F t i) := by
    unfold F
    cases t i with
    | none => exact (energy_chart_linear_poly B (a i)).temperate
    | some j => exact (energy_chart_linear_poly 1 j).temperate
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  apply expand_slots (fun i => chartEntry B (a i))
    (fun t => appellCoefficient μ (F t) Finset.univ x)
  intro i t u ht hu away
  apply appell_one_label (F t) (fun j => F (u j)) (i:=i) (c:=chartEntry B (a i)) _ _ μ _ _
    (Finset.mem_univ i)
  · intro y
    simp only [F,ht,hu,Option.elim_none,Option.elim_some]
    exact energy_chart_sum B y _
  · intro r hr j
    simp only [F,away r hr j]
  · exact fun j b => static_integrable hν hg he v hv hh (label_product_growth (tg (u j)) b)

end
end SlabHeat3D
