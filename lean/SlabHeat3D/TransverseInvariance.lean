import SlabHeat3D.StSymbolWard
import SlabHeat3D.WeakSource
import SlabHeat3D.TransverseModes

/-! # M3, Lemma st-symbol: transverse translation invariance

The slab Hamiltonian is invariant under the transverse translations
`(l,x) ↦ (l,x+c)` of the periodic face, and so is the Gibbs measure.
Hence `Σ`, `N_3` and `H=Σ^{-1}` commute with transverse translations, and
`H` is block diagonal in the transverse Fourier modes. This is the setting
in which the paper's Lemma st-symbol states `H=h(P)+εV` mode by mode
(`h(x)=a+x+εf(x)` with `a` the mode constant).
-/

namespace SlabHeat3D
open Finset Matrix MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M

/-- The transverse translation of sites by `c`. -/
def translSite (c : Face M) : Site n M ≃ Site n M :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight c)

@[simp] theorem translSite_apply (c : Face M) (s : I) : translSite c s=(s.1,s.2+c) := rfl

theorem shiftY_add (c a : Face M) : shiftY (a+c)=shiftY a+c := by
  simp only [shiftY,Prod.ext_iff,Prod.fst_add,Prod.snd_add]; exact ⟨by ring,trivial⟩
theorem shiftZ_add (c a : Face M) : shiftZ (a+c)=shiftZ a+c := by
  simp only [shiftZ,Prod.ext_iff,Prod.fst_add,Prod.snd_add]; exact ⟨trivial,by ring⟩

theorem potential_transl (ν g ε : ℝ) (c : Face M) (q : Conf) :
    potential ν g ε (fun s => q (translSite c s))=potential ν g ε q := by
  unfold potential
  have e1 := Equiv.sum_comp (translSite (n:=n) c)
    (fun s => ν^2*q s^2/2+ε*q s^4/4)
  have e2 := Equiv.sum_comp (translSite (n:=n) c)
    (fun s => (q (s.1,shiftY s.2)-q s)^2+(q (s.1,shiftZ s.2)-q s)^2)
  have e3 (j : Fin n) := Equiv.sum_comp (Equiv.addRight c)
    (fun a : Face M => (q (j.succ,a)-q (j.castSucc,a))^2)
  simp only [translSite_apply,Equiv.coe_addRight,shiftY_add,shiftZ_add] at e1 e2 e3
  simp only [translSite_apply,shiftY_add,shiftZ_add]
  rw [e1,e2]; simp only [e3]

theorem weight_transl (ν g ε : ℝ) (c : Face M) (q p : Conf) :
    weight ν g ε (fun s => q (translSite c s)) (fun s => p (translSite c s))=weight ν g ε q p := by
  unfold weight hamiltonian
  rw [potential_transl]
  congr 3
  exact Equiv.sum_comp (translSite (n:=n) c) (fun s => p s^2/2)

/-- Translation of a field, as a measurable equivalence. -/
def translField (c : Face M) : Field n M ≃ᵐ Field n M :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (translSite (n:=n) c).symm

theorem translField_apply (c : Face M) (q : Conf) (s : I) :
    translField c q s=q (translSite c s) := by
  simp [translField,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]

theorem translField_preserving (c : Face M) :
    MeasurePreserving (translField (n:=n) c) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) _

def translPhase (c : Face M) : Phase n M ≃ᵐ Phase n M :=
  MeasurableEquiv.prodCongr (translField c) (translField c)

theorem translPhase_preserving (c : Face M) :
    MeasurePreserving (translPhase (n:=n) c) volume volume :=
  (translField_preserving c).prod (translField_preserving c)

/-- **The Gibbs measure is invariant under transverse translations.** -/
theorem gibbs_transl {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (c : Face M)
    (f : Phase n M → ℝ) :
    ∫ x,f (translPhase c x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε := by
  rw [gibbs_integral_eq hν hg he,gibbs_integral_eq hν hg he]
  congr 1
  have key := (translPhase_preserving (n:=n) c).integral_comp'
    (fun x : Ph => weight ν g ε x.1 x.2*f x)
  rw [← key]
  congr 1; funext x
  have h1 : (translPhase c x).1=fun s => x.1 (translSite c s) := funext (translField_apply c x.1)
  have h2 : (translPhase c x).2=fun s => x.2 (translSite c s) := funext (translField_apply c x.2)
  simp only [h1,h2,weight_transl]

theorem positionMoment_transl {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (c : Face M)
    (i j : I) (m l : ℕ) :
    positionMoment ν g ε (translSite c i) (translSite c j) m l=positionMoment ν g ε i j m l := by
  unfold positionMoment
  conv_rhs => rw [← gibbs_transl hν hg he c (fun x => x.1 i^m*x.1 j^l)]
  congr 1; funext x
  have h1 : (translPhase c x).1=translField c x.1 := rfl
  rw [h1,translField_apply,translField_apply]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
theorem gibbsCov_transl (c : Face M) (i j : I) :
    gibbsCov n M ν g ε (translSite c i) (translSite c j)=gibbsCov n M ν g ε i j :=
  positionMoment_transl hν hg he c i j 1 1

include hν hg he in
theorem gibbsN3_transl (c : Face M) (i j : I) :
    gibbsN3 n M ν g ε (translSite c i) (translSite c j)=gibbsN3 n M ν g ε i j :=
  positionMoment_transl hν hg he c j i 1 3

include hν hg he in
/-- **`H` commutes with transverse translations.** -/
theorem exactStiffness_transl (c : Face M) (i j : I) :
    exactStiffness n M ν g ε (translSite c i) (translSite c j)=exactStiffness n M ν g ε i j := by
  have hs : (gibbsCov n M ν g ε).submatrix (translSite c) (translSite c)=gibbsCov n M ν g ε := by
    ext a b; exact gibbsCov_transl hν hg he c a b
  have := Matrix.inv_submatrix_equiv (gibbsCov n M ν g ε) (translSite (n:=n) c) (translSite c)
  rw [hs] at this
  unfold exactStiffness
  have h2 := congrFun (congrFun this i) j
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

/-! ### Mode blocks of translation invariant matrices -/

/-- Translation invariant site matrices. -/
def TranslInv (A : Matrix (Site n M) (Site n M) ℝ) : Prop :=
  ∀ (c : Face M) (i j : Site n M),A (translSite c i) (translSite c j)=A i j

/-- The layer block of `A` on the transverse mode `k`. -/
def modeBlock (A : Matrix (Site n M) (Site n M) ℝ) (k : Face M) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun l j => ∑ y : Face M,(A (l,0) (j,y) : ℂ)*modeChar k y

theorem translInv_shift {A : Matrix I I ℝ} (hA : TranslInv A) (l j : Fin (n+1)) (x y : Face M) :
    A (l,x) (j,y)=A (l,0) (j,y-x) := by
  have := hA (-x) (l,x) (j,y)
  simp only [translSite_apply,add_neg_cancel,← sub_eq_add_neg] at this
  exact this.symm

/-- **A translation invariant matrix acts on `φ ⊗ χ_k` through its block.** -/
theorem block_action {A : Matrix I I ℝ} (hA : TranslInv A) (k : Face M)
    (φ : Fin (n+1) → ℂ) (l : Fin (n+1)) (x : Face M) :
    ∑ s : I,(A (l,x) s : ℂ)*(φ s.1*modeChar k s.2)=
      (∑ j,modeBlock A k l j*φ j)*modeChar k x := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [modeBlock,sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_addRight,translInv_shift hA l j x (z+x),add_sub_cancel_right,modeChar_add]
  ring

theorem translInv_mul {A B : Matrix I I ℝ} (hA : TranslInv A) (hB : TranslInv B) :
    TranslInv (A*B) := by
  intro c i j
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp (translSite (n:=n) c)]
  exact sum_congr rfl fun s _ => by rw [hA,hB]

theorem translInv_one : TranslInv (1 : Matrix I I ℝ) := by
  intro c i j; rcases i with ⟨a,b⟩; rcases j with ⟨d,e⟩; simp [Matrix.one_apply,Prod.ext_iff]

/-- **Blocks multiply.** -/
theorem modeBlock_mul {A B : Matrix I I ℝ} (hB : TranslInv B) (k : Face M) :
    modeBlock (A*B) k=modeBlock A k*modeBlock B k := by
  ext l j
  simp only [modeBlock,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  have row (m : Fin (n+1)) (x : Face M) :
      ∑ y : Face M,(A (l,0) (m,x) : ℂ)*B (m,x) (j,y)*modeChar k y=
        ((A (l,0) (m,x) : ℂ)*modeChar k x)*∑ z : Face M,(B (m,0) (j,z) : ℂ)*modeChar k z := by
    rw [mul_sum,← Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight,translInv_shift hB m j x (z+x),add_sub_cancel_right,modeChar_add]
    ring
  simp only [sum_mul]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  exact sum_congr rfl fun x _ => row m x

theorem modeBlock_one (k : Face M) : modeBlock (1 : Matrix I I ℝ) k=1 := by
  ext l j
  simp only [modeBlock,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : l=j
  · subst h
    rw [Finset.sum_eq_single (0 : Face M)]
    · simp [modeChar_zero]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · simp [h]

include hν hg he in
theorem exactStiffness_translInv : TranslInv (exactStiffness n M ν g ε) :=
  exactStiffness_transl hν hg he

include hν hg he in
theorem gibbsCov_translInv : TranslInv (gibbsCov n M ν g ε) :=
  gibbsCov_transl hν hg he

include hν hg he in
/-- **`H` is block diagonal: on each transverse mode its block inverts that of `Σ`.** -/
theorem stiffness_block_inverse (k : Face M) :
    modeBlock (gibbsCov n M ν g ε) k*modeBlock (exactStiffness n M ν g ε) k=1 := by
  have u := gibbs_cov_unit (n:=n) (M:=M) hν hg he
  have hH : gibbsCov n M ν g ε*exactStiffness n M ν g ε=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  rw [← modeBlock_mul (exactStiffness_translInv hν hg he),hH,modeBlock_one]

end
end SlabHeat3D
