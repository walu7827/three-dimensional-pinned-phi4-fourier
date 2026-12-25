import SlabHeat3D.M4PolPair

/-!
# M4: one test grade of the residual, after the recursion is inserted

technical.tex, end of the proof of (weak), with growing.tex le:gr-identities. Grouped by the test
grade `j` (`regroup_levels`), the residual `⟨x,(∂_r+𝒦)Z_pol⟩` receives from `pair_polar_gram` and
`pair_polar_three`

`j!⟨x_j,E_jZ_j'⟩-nj!⟨x_j,E_j(Q_jZ_j)⟩-nεj!⟨x_j,E_j𝖱Z_{j-2}⟩+nε(j+2)!⟨𝖱x_j,E_{j+2}Z_{j+2}⟩`.

Inserting the recursion `Z_j'=n𝖢_jZ_j-s Z_j+nε𝖱Z_{j-2}+b_0𝒫_jZ_j` the rise cancels exactly and
(`res_grade`)

`= j![n⟨x_j,E_j𝖢_jZ_j⟩-n⟨x_j,E_jQ_jZ_j⟩-s⟨x_j,E_jZ_j⟩+b_0⟨x_j,E_j𝒫_jZ_j⟩]+nε(j+2)!⟨𝖱x_j,E_{j+2}Z_{j+2}⟩`.

The first two terms are the fourth line of le:gr-identities (`n(𝖫_{jj}-𝖢_j)Z=nε𝖯_jZ+6b_0(K_q)_{[j]}Z`),
the last the second line (the descent `-b_0(T_{ret})Z`), the `s` term the artificial damping.
-/

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- The real pairing `⟨h,E Z⟩` with a Gram-type operator on symmetric tensors. -/
def gpair {d : ℕ} (E : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1)) (h : SlotArray J (d+1))
    (Z : SlotArray J (d+1)) (hZ : SlotSymmetric Z) : ℝ :=
  ∑ t,h t*((E (symC Z hZ)).val t).re

theorem symC_add {d : ℕ} {a b : SlotArray J (d+1)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    (hab : SlotSymmetric (a+b)) : symC (a+b) hab=symC a ha+symC b hb := by
  apply Subtype.ext; funext t; simp [symC,cSlots]

theorem symC_smul {d : ℕ} (c : ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (hca : SlotSymmetric (c • a)) :
    symC (c • a) hca=(c:ℂ) • symC a ha := by
  apply Subtype.ext; funext t; simp [symC,cSlots]

theorem gpair_add {d : ℕ} (E : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1)) (h : SlotArray J (d+1))
    {a b : SlotArray J (d+1)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) (hab : SlotSymmetric (a+b)) :
    gpair E h (a+b) hab=gpair E h a ha+gpair E h b hb := by
  unfold gpair
  rw [symC_add ha hb hab,map_add,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp [mul_add]

theorem gpair_smul {d : ℕ} (E : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1)) (h : SlotArray J (d+1))
    (c : ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (hca : SlotSymmetric (c • a)) :
    gpair E h (c • a) hca=c*gpair E h a ha := by
  unfold gpair
  rw [symC_smul c ha hca,map_smul,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [SetLike.val_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  ring

/-- **One test grade of the residual, after inserting the recursion.** The rise cancels exactly. -/
theorem res_grade {d : ℕ} (E : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1)) (h : SlotArray J (d+1))
    (fact nn ε s b0 Dn : ℝ) (qZ : ℝ)
    {Z' CZ Z RZ PZ : SlotArray J (d+1)} (h' : SlotSymmetric Z') (hC : SlotSymmetric CZ) (hZ : SlotSymmetric Z)
    (hR : SlotSymmetric RZ) (hP : SlotSymmetric PZ)
    (rec : Z'=nn • CZ-s • Z+(nn*ε) • RZ+b0 • PZ) :
    fact*gpair E h Z' h'-nn*(fact*qZ)-nn*ε*(fact*gpair E h RZ hR)+Dn=
      fact*(nn*gpair E h CZ hC-nn*qZ-s*gpair E h Z hZ+b0*gpair E h PZ hP)+Dn := by
  subst rec
  have s1 : SlotSymmetric (nn • CZ) := fun p t => by simp [hC p t]
  have s2 : SlotSymmetric (s • Z) := fun p t => by simp [hZ p t]
  have s3 : SlotSymmetric ((nn*ε) • RZ) := fun p t => by simp [hR p t]
  have s4 : SlotSymmetric (b0 • PZ) := fun p t => by simp [hP p t]
  have s12 : SlotSymmetric (nn • CZ-s • Z) := fun p t => by simp [hC p t,hZ p t]
  have s123 : SlotSymmetric (nn • CZ-s • Z+(nn*ε) • RZ) := fun p t => by simp [hC p t,hZ p t,hR p t]
  have sm2 : SlotSymmetric (-(s • Z)) := fun p t => by simp [hZ p t]
  have e12 : gpair E h (nn • CZ-s • Z) s12=gpair E h (nn • CZ) s1+gpair E h (-(s • Z)) sm2 := by
    rw [← gpair_add E h s1 sm2]; rfl
  have em : gpair E h (-(s • Z)) sm2=gpair E h ((-s) • Z) (by simpa using sm2) := by
    congr 1; rw [neg_smul]
  rw [gpair_add E h s123 s4,gpair_add E h s12 s3,e12,em,gpair_smul E h nn hC s1,gpair_smul E h (-s) hZ,
    gpair_smul E h (nn*ε) hR s3,gpair_smul E h b0 hP s4]
  ring

end

end SlabHeat3D
