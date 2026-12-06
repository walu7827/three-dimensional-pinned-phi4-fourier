import SlabHeat3D.Read193Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

theorem weight_mark_at193 (σ : Sh) (B : Mat) (h : ℝ) (j : I) (c : Fin 2 → Bool) (r : Fin 2) (x y : J) :
    readWeight193 σ B h c j (placeAt r x (fun _ => y))=
      readingRowAt B h (c r) (σ r j) x*readingRowAt B h (c (r.succAbove 0)) (σ (r.succAbove 0) j) y := by
  rw [readWeight193,Fin.prod_univ_succAbove _ r,place_same,Fintype.prod_unique]
  rw [place_other]
  rfl

theorem fresh_read_term193 (σ : Sh) (B : Mat) (t h : ℝ) (i j : I) (T : ComplexSlots J k)
    {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)} {a : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (c : Fin 2 → Bool) (z : J) (w : Fin k → J) :
    read193 σ B h e c (attachThree (initialReading B t i) T) (placeAt s z w,j)=
      (initialReading B t i z:ℂ)*((newLegEntry B (t+h) (c r) i (σ r j):ℂ)*
        ∑ y,(readingRowAt B h (c (r.succAbove 0)) (σ (r.succAbove 0) j) y:ℂ)*
          attachLeg (initialReading B t i) T (otherLabels e r s a (y,w))) := by
  rw [read193,sum_mark_at r,←new_leg_shift,dotProduct,Complex.ofReal_sum,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [weight_mark_at193]
  change _*attachThree _ T (freshLabels e r s x y z w)=_
  rw [fresh_split hm hf ha am af]
  simp only [Complex.ofReal_mul]
  ring

theorem new_triple_read193 (σ : Sh) (B : Mat) (t h : ℝ) (T : I → ComplexSlots J k)
    {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)} {a : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    (c : Fin 2 → Bool) (z : J) (w : Fin k → J) (j : I) :
    read193 σ B h e c (propagateSlots B t (newTriple B T)) (placeAt s z w,j)=
      stackedRead (fun x i => initialReading B t i x) (fun j => readingRowAt B h (c (r.succAbove 0)) (σ (r.succAbove 0) j))
        (fun i j => newLegEntry B (t+h) (c r) i (σ r j))
        (fun i y v => attachLeg (initialReading B t i) (propagateSlots B t (T i))
          (otherLabels e r s a (y,v))) z w j := by
  rw [newTriple,propagate_sum]
  have g := congrFun (timed_read_sum193 σ B h e c
    (fun i => propagateSlots B t (attachThree (energyPositionRow B⁻¹ i) (T i))) j) (placeAt s z w)
  simp only [sum_apply,propagate_three] at g
  simp_rw [propagate_three]
  apply g.trans
  exact sum_congr rfl fun i _ => fresh_read_term193 σ B t h i j _ hm hf ha am af c z w

theorem new_triple_mass193 (σ : Sh) {t h D : ℝ} (ht : 0≤t) (hp : 0≤h)
    (bound : ∀ p i j,|newLegEntry U (t+h) p i j|≤D)
    (T : I → ComplexSlots J k) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cMass (read193 σ U h e c (propagateSlots U t (newTriple U T)))≤
      (readingScale ν ^ 3*D)^2*(∑ i,cMass (T i)) := by
  obtain ⟨r,hm⟩ := hit
  obtain ⟨s,hf⟩ := free_new_coordinate e
  obtain ⟨a,ha,am,af⟩ := remaining_new_coordinate hm hf (marked_ne_free _ _ _)
  rw [cMass,Fintype.sum_prod_type,sum_place s]
  simp_rw [new_triple_read193 σ U t h T hm hf ha am af c]
  have row (q : Fin 2) : ArrayOperatorBound (fun j => readingRowAt U h (c q) (σ q j))
      (readingScale ν) := by
    intro x
    exact le_trans (le_of_eq (Equiv.sum_comp (σ q)
      (fun i => (∑ y,readingRowAt U h (c q) i y*x y)^2)))
      (timed_analysis hν hg he hs hp _ x)
  apply (stacked_read_mass _ _ _ _ (front_synthesis hν hg he hs ht)
    (row (r.succAbove 0)) (fun i j => bound _ i (σ r j))).trans
  have b := sum_le_sum (s:=univ) fun i _ =>
    other_labels_mass hν hg he hs hm hf ha am af ht i (T i)
  rw [←mul_sum] at b
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by ring)

theorem propagated_read_cont193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (z : (Fin d → J) × I) :
    Continuous (fun t => read193 σ B h e c (propagateSlots B t K) z) := by
  have a := coefficient_cont B
  unfold read193 propagateSlots tensorEntry
  fun_prop
end
end SlabHeat3D.EulerSum
