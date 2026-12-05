import SlabHeat3D.IntegratedDrift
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

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Matrix contraction on the distinguished leg, with the remaining
labels kept together as a single Hilbert space. -/
def tailForm (A : Y → Y → ℝ) (u v : Y → Z → ℂ) :=
  ∑ r,∑ i,(A r i:ℂ)*(∑ t,conj (u i t)*v r t)

theorem tail_form_bound {A : Y → Y → ℝ} {c : ℝ} (hc : 0≤c)
    (ha : ArrayOperatorBound A c) (u v : Y → Z → ℂ) :
    ‖tailForm A u v‖≤c*(Real.sqrt (∑ i,∑ t,‖u i t‖^2)*Real.sqrt (∑ i,∑ t,‖v i t‖^2)) := by
  let f := fun t => cLength (fun i => u i t)
  let g' := fun t => cLength (fun i => v i t)
  have eq : tailForm A u v=∑ t,∑ r,∑ i,(A r i:ℂ)*(conj (u i t)*v r t) := by
    unfold tailForm
    simp only [mul_sum]
    rw [sum_comm (s:=(univ : Finset Z))]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ =>
    array_sesquilinear_bound hc ha (fun i => u i t) (fun i => v i t))).trans ?_)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ f g').trans_eq ?_
  simp only [f,g',c_length_sq,cMass]
  rw [sum_comm (s:=(univ : Finset Z)),sum_comm (s:=(univ : Finset Z))]

def headSlices (K : (Fin (k+1) → Y) → ℂ) (i : Y) (t : Fin k → Y) := K (slotCons i t)

theorem tail_form_error {A : Y → Y → ℝ} {c δ : ℝ} (hc : 0≤c)
    (ha : ArrayOperatorBound A c) (hd : 0≤δ) (H K : (Fin (k+1) → Y) → ℂ)
    (w z : Y → (Fin k → Y) → ℂ)
    (err : ∀ i,(∑ t,‖w i t-z i t‖^2)≤δ^2*∑ t,‖headSlices K i t‖^2) :
    ‖tailForm A (headSlices H) w-tailForm A (headSlices H) z‖≤
      c*δ*(cLength H*cLength K) := by
  have eq : tailForm A (headSlices H) w-tailForm A (headSlices H) z =
      tailForm A (headSlices H) (fun i t => w i t-z i t) := by
    simp only [tailForm,mul_sub,sum_sub_distrib]
  have h := sum_le_sum (s:=univ) (fun i _ => err i)
  rw [←mul_sum] at h
  have p : Real.sqrt (∑ i,∑ t,‖w i t-z i t‖^2)≤δ*cLength K := by
    unfold cLength cMass
    rw [slot_sum_head]
    simpa only [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd] using Real.sqrt_le_sqrt h
  rw [eq]
  refine (tail_form_bound hc ha _ _).trans ?_
  rw [show (∑ i,∑ t,‖headSlices H i t‖^2)=cMass H from (slot_sum_head (fun t => ‖H t‖^2)).symm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (Real.sqrt_nonneg _)) hc).trans_eq
    (by unfold cLength; ring)

/-- First variation on the tail only. The differentiated coordinate
has already been removed when the pair of labels is chosen. -/
def tailApprox (A : Matrix I I ℝ) (ε : ℝ) (K : X → ℂ) (i : J) (t : Fin k → J) :=
  headSlices K i t-3*(ε:ℂ)*∑ s : LegPair k,twoLegAction A s (headSlices K i) t

def slicedDrift (W A : Matrix I I ℝ) (ε : ℝ) (H K : X → ℂ) :=
  ((k+1:ℕ):ℂ)*tailForm (energyDriftMatrix W) (headSlices H) (tailApprox A ε K)

end
end SlabHeat3D
