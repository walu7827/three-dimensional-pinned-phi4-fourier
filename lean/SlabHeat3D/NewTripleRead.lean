import SlabHeat3D.FreshReading
import SlabHeat3D.StackedRead
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- Common shape in R20 (177), including the first layer. -/
def newTriple (B : Mat) (T : I → ComplexSlots J k) :=
  ∑ i,attachThree (energyPositionRow B⁻¹ i) (T i)

theorem new_triple_read (B : Mat) (t h : ℝ) (T : I → ComplexSlots J k)
    {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)} {a : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (c : Fin 2 → Bool) (z : J) (w : Fin k → J) (j : I) :
    timedRead B h e c (propagateSlots B t (newTriple B T)) (placeAt s z w,j)=
      stackedRead (fun x i => initialReading B t i x) (readingRowAt B h (c (r.succAbove 0)))
        (newLegEntry B (t+h) (c r))
        (fun i y v => attachLeg (initialReading B t i) (propagateSlots B t (T i))
          (otherLabels e r s a (y,v))) z w j := by
  rw [newTriple,propagate_sum]
  have g := congrFun (timed_read_sum B h e c
    (fun i => propagateSlots B t (attachThree (energyPositionRow B⁻¹ i) (T i))) j) (placeAt s z w)
  simp only [sum_apply,propagate_three] at g
  simp_rw [propagate_three]
  apply g.trans
  exact sum_congr rfl fun i _ => fresh_read_term B t h i j _ hm hf ha am af c z w

theorem new_triple_mass {t h D : ℝ} (ht : 0≤t) (hp : 0≤h)
    (bound : ∀ p i j,|newLegEntry U (t+h) p i j|≤D)
    (T : I → ComplexSlots J k) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cMass (timedRead U h e c (propagateSlots U t (newTriple U T)))≤
      (readingScale ν ^ 3*D)^2*(∑ i,cMass (T i)) := by
  obtain ⟨r,hm⟩ := hit
  obtain ⟨s,hf⟩ := free_new_coordinate e
  obtain ⟨a,ha,am,af⟩ := remaining_new_coordinate hm hf (marked_ne_free _ _ _)
  rw [cMass,Fintype.sum_prod_type,sum_place s]
  simp_rw [new_triple_read U t h T hm hf ha am af c]
  apply (stacked_read_mass _ _ _ _ (front_synthesis hν hg he hs ht)
    (timed_analysis hν hg he hs hp _) (bound _)).trans
  have b := sum_le_sum (s:=univ) fun i _ =>
    other_labels_mass hν hg he hs hm hf ha am af ht i (T i)
  rw [←mul_sum] at b
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by ring)

end
end SlabHeat3D
