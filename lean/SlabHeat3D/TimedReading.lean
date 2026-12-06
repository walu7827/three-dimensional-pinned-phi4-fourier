import SlabHeat3D.CoefficientKernel
import SlabHeat3D.MarkedLayout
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


/-- The row aᵢᵀ S(h)ᵀ or bᵢᵀ S(h)ᵀ. Only the two marked
legs see this additional time. -/
def readingRowAt (B : Mat) (h : ℝ) (p : Bool) (i : I) (x : J) :=
  ∑ y,siteReadingRow B⁻¹ p i y*coefficientEntry B h y x

theorem reading_row_zero (B : Mat) (p : Bool) (i : I) (x : J) :
    readingRowAt B 0 p i x=siteReadingRow B⁻¹ p i x := by
  simp [readingRowAt,coefficient_entry_zero,mul_ite]

theorem reading_row_add (B : Mat) (h t : ℝ) (p : Bool) (i : I) (x : J) :
    readingRowAt B (t+h) p i x=∑ y,readingRowAt B h p i y*coefficientEntry B t y x := by
  rw [add_comm]
  simp only [readingRowAt,coefficient_entry_add,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem reading_row_state (B : Mat) (h : ℝ) (p : Bool) (i : I) (x : J) :
    readingRowAt B h p i x=oneStateFlow B h (siteReadingRow B⁻¹ p i) x := by
  have e := coefficient_state_flow_duality B (Pi.single x 1) (siteReadingRow B⁻¹ p i) h
  rw [dotProduct_comm] at e
  simpa [dotProduct,Pi.single_apply,ite_mul,readingRowAt,coefficientEntry] using e

def readWeight (B : Mat) (h : ℝ) (c : Fin 2 → Bool) (i : I) (b : Fin 2 → J) :=
  ∏ r,readingRowAt B h (c r) i (b r)

def timedRead (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (z : (Fin d → J) × I) :=
  ∑ b,(readWeight B h c z.2 b:ℂ)*K (putMarks e b z.1)

theorem timed_read_zero (B : Mat) (s : LegPair k) (p q : Bool) (K : ComplexSlots J k) :
    timedRead B 0 (pairLayout s) ![p,q] K=sameSiteRead B⁻¹ s p q K := by
  funext z
  simp [timedRead,readWeight,Fin.prod_univ_two,reading_row_zero,sameSiteRead,putMarks,fillLegs]

theorem timed_read_reorder (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (p : Equiv.Perm (Fin 2)) (q : Equiv.Perm (Fin d)) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (v : Fin d → J) (i : I) :
    timedRead B h ((Equiv.sumCongr p q).trans e) c K (v,i)=
      timedRead B h e (c ∘ p.symm) K (slotPerm q.symm v,i) := by
  unfold timedRead
  rw [←(slotPerm p.symm).sum_comp (fun b =>
    (readWeight B h (c ∘ p.symm) i b:ℂ)*K (putMarks e b (slotPerm q.symm v)))]
  apply sum_congr rfl; intro b _
  have a : readWeight B h c i b=readWeight B h (c ∘ p.symm) i (slotPerm p.symm b) :=
    (p.symm.prod_comp (fun r => readingRowAt B h (c r) i (b r))).symm
  have w : putMarks ((Equiv.sumCongr p q).trans e) b v=
      putMarks e (slotPerm p.symm b) (slotPerm q.symm v) := by
    funext j
    obtain ⟨u,rfl⟩ := e.surjective j
    simp only [putMarks,Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    cases u <;> rfl
  dsimp only
  rw [a,w]

end
end SlabHeat3D
