import SlabHeat3D.HarmonicVertexCumulant
import SlabHeat3D.DegreeDerivatives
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

/-- The sign and 1/4 in the Hamiltonian turn the four external
pairings into -4!/4. No order of the external family is fixed. -/
def vertexEntry (a : α → J) (b : Finset α) :=
  if b.card=4 then (-6:ℝ)*∑ i : I,∏ j ∈ b,chartEntry U⁻¹ (.inl i) (a j) else 0

variable [Fintype α]

theorem energy_cumulant_slope (a : α → J) (hne : s.Nonempty) :
    HasDerivWithinAt (fun t => jointCumulant (μ t) (Y ∘ a) s)
      (ε*vertexEntry hν hg he hs a s) W 0 := by
  have h := ((hartree_cumulant_variations hν hg he hs s hne (Y ∘ a)
    (fun i => (energy_chart_linear_poly U (a i)).temperate)).2.2 0 (by simp)).1
  change HasDerivWithinAt _ (-ε*∑ i,insertedOnce v (μ 0) (fun j x => energyChart U x (a j)) s i) _ _ at h
  rw [static_law_harmonic] at h
  simp_rw [fun i => energy_quartic_cumulant hν hg he hs a hne i] at h
  apply h.congr_deriv
  by_cases e : s.card=4
  · simp only [vertexEntry,if_pos e,←mul_sum]
    ring
  simp [vertexEntry,e]

theorem energy_crossing_slope (a : α → J) (A s : Finset α) :
    HasDerivWithinAt (fun t => ∑ p ∈ crossingPartitions A s,
      ∏ q ∈ p.parts,jointCumulant (μ t) (Y ∘ a) q)
      (ε*∑ p ∈ crossingPartitions A s,∑ b ∈ p.parts,
        (∏ q ∈ p.parts.erase b,jointCumulant ρ (Y ∘ a) q)*vertexEntry hν hg he hs a b) W 0 := by
  rw [mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro p _
  have h := HasDerivWithinAt.fun_finset_prod (u:=p.parts)
    (f:=fun b t => jointCumulant (μ t) (Y ∘ a) b)
    (f':=fun b => ε*vertexEntry hν hg he hs a b)
    (fun b hb => energy_cumulant_slope hν hg he hs a (p.nonempty_of_mem_parts hb))
  apply h.congr_deriv
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [smul_eq_mul,static_law_harmonic]
  ring

theorem energy_gram_slope (a d : Fin k → J) :
    let z := Sum.elim a d
    let A := leftLabels (Fin k) (Fin k)
    HasDerivWithinAt (fun t => energyAppellGram U (μ t) a d)
      (ε*∑ p ∈ crossingPartitions A univ,∑ b ∈ p.parts,
        (∏ q ∈ p.parts.erase b,jointCumulant ρ (Y ∘ z) q)*vertexEntry hν hg he hs z b) W 0 := by
  intro z A
  have e (t : ℝ) (ht : t ∈ W) : energyAppellGram U (μ t) a d=
      ∑ p ∈ crossingPartitions A univ,∏ q ∈ p.parts,jointCumulant (μ t) (Y ∘ z) q := by
    have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
    letI := static_probability hν hg he v hv ht
    let l : Fin k ↪ Fin k ⊕ Fin k := ⟨Sum.inl,Sum.inl_injective⟩
    let r : Fin k ↪ Fin k ⊕ Fin k := ⟨Sum.inr,Sum.inr_injective⟩
    have left : univ ∩ A=univ.map l := by rw [univ_inter]; rfl
    have right : univ\A=univ.map r := by
      ext i
      cases i <;> simp [A,leftLabels,r]
    have b := (static_appell_gram hν hg he ht v hv (Y ∘ z)
      (fun i => (energy_chart_linear_poly U (z i)).temperate) A univ).2
    rw [left,right] at b
    simp_rw [appell_map] at b
    exact b
  exact (energy_crossing_slope hν hg he hs z A univ).congr e (e 0 (by simp))

end
end SlabHeat3D
