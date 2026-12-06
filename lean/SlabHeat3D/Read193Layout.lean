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
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)

theorem same_marks_length193 (σ : Sh) (B : Mat) (h : ℝ) (K : ComplexSlots J k)
    (e : MarkLayout k d) (f : MarkLayout k l) (a : ∀ i,e (.inl i)=f (.inl i))
    (c : Fin 2 → Bool) :
    cLength (read193 σ B h e c K)=cLength (read193 σ B h f c K) := by
  have card := (Fintype.card_congr e).trans (Fintype.card_congr f).symm
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have eq : l=d := by omega
  subst l
  have p (i : Fin d) : ∃ j : Fin d,f (.inr j)=e (.inr i) := by
    obtain ⟨u,hu⟩ := f.surjective (e (.inr i))
    cases u with
    | inl j => rw [←a] at hu; exact False.elim (Sum.inl_ne_inr (e.injective hu))
    | inr j => exact ⟨j,hu⟩
  choose q hq using p
  have inj : Function.Injective q := by
    intro i j eq
    apply Sum.inr.inj
    apply e.injective
    rw [←hq,←hq,eq]
  let Q := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
  have w : (Equiv.sumCongr (Equiv.refl _) Q).trans f=e := by
    apply Equiv.ext; intro i
    cases i with
    | inl j => exact (a j).symm
    | inr j => exact hq j
  unfold cLength cMass
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,←w]
  have z (v : Fin d → J) (i : I) :
      read193 σ B h ((Equiv.sumCongr (Equiv.refl _) Q).trans f) c K (v,i)=
        read193 σ B h f c K (slotPerm Q.symm v,i) := by
    unfold read193
    apply sum_congr rfl; intro b _
    congr 2
    funext j
    obtain ⟨u,rfl⟩ := f.surjective j
    simp only [putMarks,Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    cases u <;> rfl
  simp_rw [z]
  exact (slotPerm Q.symm).sum_comp (fun v => ∑ i,‖read193 σ B h f c K (v,i)‖^2)

def size193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (x : ComplexSlots J k) := cLength (read193 σ B h e c x)/Real.sqrt V

theorem size193_smul (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) (b : ℂ) :
    size193 σ B h e c (b • x)=‖b‖*size193 σ B h e c x := by
  have eq : read193 σ B h e c (b • x)=b • read193 σ B h e c x := by
    funext z
    simp only [read193,Pi.smul_apply,smul_eq_mul,mul_left_comm _ b,←mul_sum]
  rw [size193,eq,coeff_smul,mul_div_assoc,size193]

open Fin.CommRing

def rows193 (n M : ℕ) [NeZero M] (u : RelativeStep) : Fin 2 → Equiv.Perm (Site n M) :=
  ![Equiv.refl _,Equiv.addRight (wrapStep n M u)]

/-- Fixed relative displacement. The transverse directions are periodic.
The normal translation is used only on rows with the specified signed
distance in the open slab. No propagation matrix is periodized. -/
def offset193 (u : RelativeStep) (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) (z : (Fin d → J) × I) :=
  if ((z.2+wrapStep n M u).1.val:ℤ)-z.2.1.val=u.1 then
    read193 (rows193 n M u) B h e c x z
  else 0

theorem offset193_le (u : RelativeStep) (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) :
    cLength (offset193 u B h e c x)/Real.sqrt V≤size193 (rows193 n M u) B h e c x := by
  unfold size193 cLength cMass
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply sum_le_sum; intro z _
  unfold offset193
  split
  · exact le_rfl
  · simp

end
end SlabHeat3D.EulerSum
