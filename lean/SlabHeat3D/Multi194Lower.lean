import SlabHeat3D.Multi194Cut
import SlabHeat3D.Multi194Labels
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

variable {k l : ℕ}
local notation "X" => ComplexSlots J l
local notation "A" => leftLabels (Fin k) (Fin l)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "μ" => staticLaw ν 1 ε v₀
local notation "γ" => gibbs n M ν 1 ε
local notation "ρ" => referenceGibbs U
local notation "P" => tensorEntry (chartEntry U)

theorem lower_entries194 (lt : k<l) (x : Fin k → J) (y : Fin l → J) :
    (∑ q ∈ others194 k l,matrix194 p a s q false x y)=
      rawAppellGram γ x y-rawAppellGram ρ x y := by
  classical
  have eq : others194 k l=crossingPartitions A univ := by
    unfold others194
    apply filter_true_of_mem
    intro q h
    by_contra e
    exact lt.ne (((blocks194 h lt.le).mp e).1)
  have f (t : ℝ) (ht : t ∈ W) :
      (∑ q ∈ crossingPartitions A univ,rawPart194 p a s q (Sum.elim x y) t)=
        rawAppellGram (μ t) x y :=
    (raw_appell_expansion p zero_le_one a s ht x y).2.symm
  simp only [matrix194,residual194,Bool.false_eq_true,if_false,sub_zero,eq,sum_sub_distrib]
  rw [f 1 (by simp),f 0 (by simp),static_law_actual,static_law_harmonic]

theorem sandwich194 (D : (Fin k → J) → (Fin l → J) → ℝ) (K : X) :
    chartAction194 U (act194 D (chartAction194 U K))=
      act194 (arraySandwich P P D) K := by
  have sym (x y : Fin l → J) : P x y=P y x :=
    prod_congr rfl fun _ _ => physical_chart_symmetric p zero_le_one a s _ _
  funext x
  simp only [chartAction194,act194,arraySandwich,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  rw [sym j y]
  ring

theorem lower_chart194 (lt : k<l) :
    arraySandwich P P (fun (x : Fin k → J) (y : Fin l → J) =>
      ∑ q ∈ others194 k l,matrix194 p a s q false x y)=energyAppellGram U γ := by
  funext x y
  have eq (t : ℝ) (ht : t ∈ W) :
      energyAppellGram U (μ t) x y=arraySandwich P P (rawAppellGram (μ t)) x y :=
    (energy_gram_change p zero_le_one a s ht U x y).2
  have g := eq 1 (by simp)
  have z := eq 0 (by simp)
  rw [static_law_actual] at g
  rw [static_law_harmonic,harmonic_unequal_entry p zero_le_one a s x y lt.ne] at z
  simp_rw [lower_entries194 p a s lt]
  simp only [array_sandwich_sub,←g,←z,sub_zero]

end
end SlabHeat3D.EulerSum
