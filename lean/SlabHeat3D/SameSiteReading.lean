import SlabHeat3D.PositionDriftSign
import SlabHeat3D.ReadingLegs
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
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

/-- Both readings use the same site. The site and every remaining
label are output coordinates of a single tensor. -/
def sameSiteRead (A : Matrix I I ℝ) (s : LegPair k) (p q : Bool)
    (K : (Fin k → J) → ℂ) (z : (Fin (k-2) → J) × I) :=
  ∑ b : Fin 2 → J,(siteReadingRow A p z.2 (b 0):ℂ)*
    (siteReadingRow A q z.2 (b 1):ℂ)*K (fillLegs s b z.1)

private def readValues (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) : Finset ℝ := by
  classical
  exact insert 0 (univ.image (fun w : LegPair k × Bool × Bool =>
    cLength (sameSiteRead A w.1 w.2.1 w.2.2 K)/Real.sqrt V))

private theorem read_zero (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) :
    0 ∈ readValues A K := by
  classical
  exact mem_insert_self _ _

/-- R20 p₂(K;0). Maximize after taking the normalized Hilbert–Schmidt
norm. The extra zero gives the empty maximum when there are no pairs. -/
def pairAtZero (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) :=
  (readValues A K).max' ⟨0,read_zero A K⟩

theorem pair_at_zero_nonneg (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) :
    0≤pairAtZero A K := le_max' _ _ (read_zero A K)

theorem same_site_le (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) (s : LegPair k) (p q : Bool) :
    cLength (sameSiteRead A s p q K)/Real.sqrt V≤pairAtZero A K := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨(s,p,q),mem_univ _,rfl⟩)

theorem pair_at_zero_le (A : Matrix I I ℝ) (K : (Fin k → J) → ℂ) {r : ℝ} (hr : 0≤r)
    (h : ∀ s p q,cLength (sameSiteRead A s p q K)/Real.sqrt V≤r) :
    pairAtZero A K≤r := by
  classical
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with e | m
  · exact e ▸ hr
  obtain ⟨⟨s,p,q⟩,_,rfl⟩ := mem_image.mp m
  exact h s p q

theorem read_two_coordinates (A : Matrix I I ℝ) (s : LegPair k) (p q : Bool)
    (K : (Fin k → J) → ℂ) (t : Fin (k-2) → J) (i : I) :
    sameSiteRead A s p q K (t,i)=
      ∑ x,∑ y,(siteReadingRow A p i x:ℂ)*(siteReadingRow A q i y:ℂ)*K (fillLegs s ![x,y] t) := by
  rw [sameSiteRead,sum_two_coordinates]
  rfl

end
end SlabHeat3D
