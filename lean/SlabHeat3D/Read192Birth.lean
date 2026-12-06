import SlabHeat3D.Read192Roots
import SlabHeat3D.Read192Old
namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s

local notation "J" => SlabCoord S

def site192 : J → S := Sum.elim id id

theorem new_zero192 (c : Bool) (i j : S) :
    newLegEntry U 0 c i j=if c then 0 else K⁻¹ i j := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) p zero_le_one a s).2.2
  have eq : K⁻¹=U⁻¹*U⁻¹ᵀ := by
    rw [inv,←physical_energy_root_square,Matrix.mul_inv_rev]
  cases c <;> simp [newLegEntry,initialReading,oneCoefficientFlow,siteReadingRow,
    energyPositionRow,chartEntry,dotProduct,Fintype.sum_sum_type,eq,Matrix.mul_apply,mul_comm]

omit [NeZero M] in
private theorem row_range192 {A : Mat} {r : ℕ} (h : range192 r A)
    (c : Bool) (i : S) (x : J) (far : r<slabSteps i (site192 x)) :
    siteReadingRow A c i x=0 := by
  cases c <;> cases x
  · exact h _ _ far
  · rfl
  · rfl
  · rename_i j
    have ne : i≠j := by rintro rfl; simp [site192,slab_steps_self] at far
    simp [siteReadingRow,chartEntry,ne]

private theorem row_error192 {A B : Mat} {δ : ℝ} (h : ArrayOperatorBound (A-B) δ) (c : Bool) :
    ArrayOperatorBound (fun i x => siteReadingRow A c i x-siteReadingRow B c i x) δ := by
  intro x
  cases c
  · simp only [siteReadingRow,Bool.false_eq_true,↓reduceIte,Fintype.sum_sum_type,chartEntry,
      sub_self,zero_mul,sum_const_zero,add_zero]
    exact (h (fun j => x (.inl j))).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
  · simp [siteReadingRow,Fintype.sum_sum_type,chartEntry]
    positivity

/-- The two matrices in R22 at birth, for both component choices.
The same distance works before choosing the size or the coupling. -/
theorem birth_rows192 {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (c : Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ (F : Matrix (Site n M) (Site n M) ℝ) (L : Site n M → SlabCoord (Site n M) → ℝ),
        range192 r F ∧ (∀ i x,r<slabSteps i (site192 x) → L i x=0) ∧
        ArrayOperatorBound (fun i j => newLegEntry B 0 c i j-F i j) δ ∧
        ArrayOperatorBound (fun i x => readingRowAt B 0 c i x-L i x) δ := by
  obtain ⟨_,Q,hQ⟩ := roots192 p hd
  obtain ⟨P,hP⟩ := green192 p hd
  refine ⟨max P.natDegree Q.natDegree,?_⟩
  intro n M _ ε a s c
  let H := physicalHartree n M p zero_le_one a s
  let F := Polynomial.aeval H P
  let L := Polynomial.aeval H Q
  obtain ⟨rf,bf⟩ := hP n M a s
  obtain ⟨_,rl,_,bl⟩ := hQ n M a s
  refine ⟨if c then 0 else F,siteReadingRow L c,?_,?_,?_,?_⟩
  · intro i j far
    split
    · rfl
    · exact rf i j (lt_of_le_of_lt (le_max_left _ _) far)
  · exact fun i x far => row_range192 rl c i x (lt_of_le_of_lt (le_max_right _ _) far)
  · simp_rw [new_zero192]
    cases c
    · exact array192 bf
    · intro x
      simp
      positivity
  · simp_rw [reading_row_zero]
    exact row_error192 (array192 bl) c

end
end SlabHeat3D.EulerSum
