import SlabHeat3D.EnergyAppell
import SlabHeat3D.GramIntegralChange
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

/-- Divide each output and input occurrence array by the square root
of its own factorial, as in the symmetric tensor metric. -/
def gramScale (k l : ℕ) := Real.sqrt (k.factorial:ℝ)*Real.sqrt (l.factorial:ℝ)

theorem gram_scale_one (k l : ℕ) : 1≤gramScale k l := by
  have a (j : ℕ) : 1≤Real.sqrt (j.factorial:ℝ) := by
    have e : (1:ℝ)≤j.factorial := by exact_mod_cast Nat.factorial_pos j
    simpa using Real.sqrt_le_sqrt e
  exact one_le_mul_of_one_le_of_one_le (a k) (a l)

def normalizedGram (B : Matrix I I ℝ) (ρ : Measure (Phase n M))
    (a : Fin k → J) (d : Fin l → J) := energyAppellGram B ρ a d/gramScale k l

def chartBlock (B : Matrix I I ℝ) (A : (Fin k → J) → (Fin l → J) → ℝ)
    (a : Fin k → J) (d : Fin l → J) :=
  arraySandwich (tensorEntry (chartEntry B)) (tensorEntry (chartEntry B)) A a d/gramScale k l

include hh in
theorem energy_gram_change (B : Matrix I I ℝ) (a : Fin k → J) (d : Fin l → J) :
    Integrable (fun x => energyAppell B μ a x*energyAppell B μ d x) μ ∧
    energyAppellGram B μ a d=arraySandwich (tensorEntry (chartEntry B))
      (tensorEntry (chartEntry B)) (rawAppellGram μ) a d := by
  unfold energyAppellGram
  simp_rw [energy_appell_change hν hg he hs hh]
  exact gram_integral_change μ (rawAppell μ) (rawAppell μ)
    (fun i j => (raw_appell_expansion hν hg he hs hh i j).1)
    (tensorEntry (chartEntry B) a) (tensorEntry (chartEntry B) d)

include hh in
theorem normalized_gram_change (B : Matrix I I ℝ) (a : Fin k → J) (d : Fin l → J) :
    normalizedGram B μ a d=chartBlock B (rawAppellGram μ) a d := by
  rw [normalizedGram,chartBlock,(energy_gram_change hν hg he hs hh B a d).2]

theorem chart_block_sub (B : Matrix I I ℝ) (A C : (Fin k → J) → (Fin l → J) → ℝ)
    (a : Fin k → J) (d : Fin l → J) :
    chartBlock B (fun i j => A i j-C i j) a d=chartBlock B A a d-chartBlock B C a d := by
  simp only [chartBlock,array_sandwich_sub,sub_div]

theorem chart_block_scale (B : Matrix I I ℝ) (A : (Fin k → J) → (Fin l → J) → ℝ)
    (c : ℝ) (a : Fin k → J) (d : Fin l → J) :
    chartBlock B (fun i j => c*A i j) a d=c*chartBlock B A a d := by
  simp only [chartBlock,array_sandwich_scale,mul_div_assoc]

theorem chart_block_bound {A : (Fin k → J) → (Fin l → J) → ℝ} {R : ℝ} (hr : 0≤R)
    (ha : ArrayOperatorBound A R) :
    ArrayOperatorBound (chartBlock U A) (forwardCost ν g^k*(R*forwardCost ν g^l)) := by
  have a := array_sandwich_bound (physical_chart_tensor hν hg he hs k).1
    (physical_chart_tensor hν hg he hs l).2 ha
  have hp := zero_le_one.trans (forward_cost_one (ν:=ν) hg)
  have h1 := gram_scale_one k l
  exact array_bound_div (zero_lt_one.trans_le h1)
    (array_bound_mono a (by positivity) (le_mul_of_one_le_left (by positivity) h1))

end
end SlabHeat3D
