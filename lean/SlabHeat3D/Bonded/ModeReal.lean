import SlabHeat3D.Bonded.ColumnSymmetry
import SlabHeat3D.TransverseInvariance
import SlabHeat3D.SymbolCalculus

/-! # M3, Lemma st-symbol: real transverse modes and `H=K+εN₃H` in a mode

Paper (stability.tex): "Fix a real transverse mode. Then the harmonic
stiffness is `K=aI+P`"; Lemma st-symbol states `H=h(P)+εV` in the mode.

The Gibbs measure is invariant under the transverse inversion
`(l,x) ↦ (l,-x)`, hence so are `Σ`, `N₃`, `H` and `N₃H`. For such a
matrix the mode block `∑_y A_{(l,0),(j,y)}w_k(y)` equals its complex
conjugate (`w_k(-y)=\overline{w_k(y)}`), so it is real. The block of the
harmonic stiffness `K` is `modeMat` (`(ν²+gτ_k+2g)I+gP`), and the Ward
identity `H=K+εN₃H` (`exact_stiffness_ward`) becomes, mode by mode,
`H_k=modeMat_k+ε(N₃H)_k` for the real blocks.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The transverse inversion -/

section Inversion
variable {n M : ℕ} [NeZero M]

/-- The transverse inversion `(l,x) ↦ (l,-x)`. -/
def transInv : Site n M ≃ Site n M := (Equiv.refl _).prodCongr (Equiv.neg _)

@[simp] theorem transInv_apply (s : Site n M) : transInv s=(s.1,-s.2) := rfl

omit [NeZero M] in
theorem neg_shiftY (x : Face M) : -shiftY (-x-((1,0) : Face M))=x := by
  simp only [shiftY,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]; constructor <;> ring
omit [NeZero M] in
theorem neg_shiftZ (x : Face M) : -shiftZ (-x-((0,1) : Face M))=x := by
  simp only [shiftZ,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]; constructor <;> ring
omit [NeZero M] in
theorem neg_inner_Y (x : Face M) : -(-x-((1,0) : Face M))=shiftY x := by
  simp only [shiftY,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]; constructor <;> ring
omit [NeZero M] in
theorem neg_inner_Z (x : Face M) : -(-x-((0,1) : Face M))=shiftZ x := by
  simp only [shiftZ,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]; constructor <;> ring

/-- `∑_x f(-shift(x),-x)=∑_x f(x,shift(x))` for a unit shift. -/
theorem trans_bond_sum (sh : Face M → Face M) (e : Face M) (h1 : ∀ x,-sh (-x-e)=x)
    (h2 : ∀ x,-(-x-e)=sh x) (F : Face M → Face M → ℝ) :
    (∑ x : Face M,F (-sh x) (-x))=∑ x : Face M,F x (sh x) := by
  let σ : Face M ≃ Face M := (Equiv.neg _).trans (Equiv.subRight e)
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun x _ => ?_
  simp only [σ,Equiv.trans_apply,Equiv.neg_apply,Equiv.subRight_apply,h1,h2]

theorem potential_inv (ν g ε : ℝ) (q : Field n M) :
    SlabHeat3D.potential ν g ε (fun s => q (transInv s))=SlabHeat3D.potential ν g ε q := by
  unfold SlabHeat3D.potential
  have e1 := Equiv.sum_comp (transInv (n:=n) (M:=M)) (fun s => ν^2*q s^2/2+ε*q s^4/4)
  have e3 (j : Fin n) := Equiv.sum_comp (Equiv.neg (Face M))
    (fun a : Face M => ((q (j.succ,a)-q (j.castSucc,a))^2 : ℝ))
  simp only [transInv_apply,Equiv.neg_apply] at e1 e3
  simp only [transInv_apply]
  rw [e1]; simp only [e3]
  congr 2
  congr 1
  have ss (F : Site n M → ℝ) : ∑ s,F s=∑ l,∑ x : Face M,F (l,x) := Fintype.sum_prod_type F
  rw [ss,ss]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_add_distrib,sum_add_distrib]
  have tY := trans_bond_sum (M:=M) shiftY ((1,0) : Face M) neg_shiftY neg_inner_Y
    (fun u v => (q (l,u)-q (l,v))^2)
  have tZ := trans_bond_sum (M:=M) shiftZ ((0,1) : Face M) neg_shiftZ neg_inner_Z
    (fun u v => (q (l,u)-q (l,v))^2)
  simp only at tY tZ
  rw [tY,tZ]
  congr 1 <;> refine sum_congr rfl fun x _ => by ring

theorem weight_inv (ν g ε : ℝ) (q p : Field n M) :
    SlabHeat3D.weight ν g ε (fun s => q (transInv s)) (fun s => p (transInv s))=
      SlabHeat3D.weight ν g ε q p := by
  unfold SlabHeat3D.weight SlabHeat3D.hamiltonian
  rw [potential_inv]
  congr 3
  exact Equiv.sum_comp (transInv (n:=n) (M:=M)) (fun s => p s^2/2)

def invField : Field n M ≃ᵐ Field n M :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (transInv (n:=n) (M:=M)).symm

theorem invField_apply (q : Field n M) (s : Site n M) : invField q s=q (transInv s) := by
  simp [invField,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]

def invPhase : Phase n M ≃ᵐ Phase n M := MeasurableEquiv.prodCongr invField invField

theorem invPhase_preserving : MeasurePreserving (invPhase (n:=n) (M:=M)) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).prod
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _)

/-- **The Gibbs measure is invariant under the transverse inversion.** -/
theorem gibbs_inv {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (f : Phase n M → ℝ) :
    ∫ x,f (invPhase x) ∂SlabHeat3D.gibbs n M ν g ε=∫ x,f x ∂SlabHeat3D.gibbs n M ν g ε := by
  rw [gibbs_integral_eq hν hg he,gibbs_integral_eq hν hg he]
  congr 1
  have key := (invPhase_preserving (n:=n) (M:=M)).integral_comp'
    (fun x : Phase n M => SlabHeat3D.weight ν g ε x.1 x.2*f x)
  rw [← key]
  congr 1; funext x
  have h1 : (invPhase x).1=fun s => x.1 (transInv s) := funext (invField_apply x.1)
  have h2 : (invPhase x).2=fun s => x.2 (transInv s) := funext (invField_apply x.2)
  simp only [h1,h2,weight_inv]

theorem moment_inv {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (p : ℕ) (i j : Site n M) :
    ∫ x,x.1 (transInv i)^p*x.1 (transInv j) ∂SlabHeat3D.gibbs n M ν g ε=
      ∫ x,x.1 i^p*x.1 j ∂SlabHeat3D.gibbs n M ν g ε := by
  rw [← gibbs_inv hν hg he (fun x => x.1 i^p*x.1 j)]
  congr 1; funext x
  show _=invField x.1 i^p*invField x.1 j
  rw [invField_apply,invField_apply]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
theorem stiffness_inv (i k : Site n M) :
    exactStiffness n M ν g ε (transInv i) (transInv k)=exactStiffness n M ν g ε i k := by
  have hs : (SlabHeat3D.gibbsCov n M ν g ε).submatrix transInv transInv=SlabHeat3D.gibbsCov n M ν g ε := by
    ext x y; simp only [Matrix.submatrix_apply]; rw [cov_moment,cov_moment]
    exact moment_inv hν hg he 1 x y
  have := Matrix.inv_submatrix_equiv (SlabHeat3D.gibbsCov n M ν g ε) (transInv (n:=n) (M:=M)) transInv
  rw [hs] at this
  have h2 := congrFun (congrFun this i) k
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

include hν hg he in
theorem n3Stiff_inv (i k : Site n M) :
    n3Stiff n M ν g ε (transInv i) (transInv k)=n3Stiff n M ν g ε i k := by
  unfold n3Stiff
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (transInv (n:=n) (M:=M))]
  refine sum_congr rfl fun j _ => ?_
  rw [n3_moment,n3_moment,moment_inv hν hg he,stiffness_inv hν hg he]

end Inversion

/-! ### Real mode blocks -/

section Blocks
variable {n M : ℕ} [NeZero M]

theorem modeChar_neg_conj (k x : Face M) : modeChar k (-x)=starRingEnd ℂ (modeChar k x) := by
  simp only [modeChar,Prod.fst_neg,Prod.snd_neg,mul_neg,AddChar.map_neg_eq_conj,map_mul]

/-- For an inversion invariant matrix the mode block is real. -/
theorem modeBlock_real {A : Matrix (Site n M) (Site n M) ℝ}
    (hA : ∀ i k,A (transInv i) (transInv k)=A i k) (k : Face M) (l j : Fin (n+1)) :
    ((modeBlock A k l j).re : ℂ)=modeBlock A k l j := by
  have hc : starRingEnd ℂ (modeBlock A k l j)=modeBlock A k l j := by
    unfold modeBlock
    rw [map_sum,← Equiv.sum_comp (Equiv.neg (Face M))]
    refine sum_congr rfl fun y _ => ?_
    have h := hA (l,0) (j,y)
    simp only [transInv_apply,neg_zero] at h
    simp only [Equiv.neg_apply,map_mul,Complex.conj_ofReal,← modeChar_neg_conj,neg_neg,h]
  exact Complex.conj_eq_iff_re.1 hc

/-- The real block. -/
def realBlock (A : Matrix (Site n M) (Site n M) ℝ) (k : Face M) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun l j => (modeBlock A k l j).re

theorem modeBlock_add (A B : Matrix (Site n M) (Site n M) ℝ) (k : Face M) :
    modeBlock (A+B) k=modeBlock A k+modeBlock B k := by
  ext l j; simp only [modeBlock,Matrix.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem modeBlock_smul (c : ℝ) (A : Matrix (Site n M) (Site n M) ℝ) (k : Face M) :
    modeBlock (c • A) k=(c : ℂ) • modeBlock A k := by
  ext l j; simp only [modeBlock,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem hartree_transpose (ν g : ℝ) :
    (SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M))ᵀ=SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M) := by
  simp only [SlabHeat3D.hartreeMatrix,transpose_add,diagonal_transpose,transpose_smul,transpose_mul,transpose_transpose]

theorem modeMat_transpose (ν g : ℝ) (k : Face M) : (modeMat n ν g k)ᵀ=modeMat n ν g k := by
  have hP : (pathMatrix (n+1))ᵀ=pathMatrix (n+1) := by
    have := (pathMatrix_selfAdjoint (N:=n+1))
    rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  simp only [modeMat,transpose_add,transpose_smul,transpose_one,hP]

/-- **The mode block of the harmonic stiffness is `modeMat`.** -/
theorem modeBlock_hartree (ν g : ℝ) (k : Face M) (l j : Fin (n+1)) :
    modeBlock (SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M)) k l j=(modeMat n ν g k l j : ℂ) := by
  classical
  set K := SlabHeat3D.hartreeMatrix ν g 0 (0 : Field n M)
  let δ : Field n M := Pi.single (l,0) 1
  have h := mode_layer_action ν g k δ j
  have lhs : complexLayerPair (modeChar k) (K *ᵥ δ) j=∑ x,(K (j,x) (l,0) : ℂ)*modeChar k x := by
    unfold complexLayerPair
    refine sum_congr rfl fun x _ => ?_
    simp only [δ,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',
      mem_univ,if_true]
    ring
  have rhs (i : Fin (n+1)) : complexLayerPair (modeChar k) δ i=if i=l then 1 else 0 := by
    unfold complexLayerPair
    by_cases hi : i=l
    · subst hi
      rw [sum_eq_single (0 : Face M) (fun b _ hb => by simp [δ,Prod.ext_iff,hb])
        (by simp),if_pos rfl]
      simp [δ,modeChar_zero]
    · rw [if_neg hi]
      refine sum_eq_zero fun x _ => ?_
      simp [δ,Prod.ext_iff,hi]
  rw [lhs] at h
  simp only [rhs,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  have sym (x : Face M) : K (j,x) (l,0)=K (l,0) (j,x) := by
    rw [← Matrix.transpose_apply K (l,0) (j,x),hartree_transpose]
  simp only [sym] at h
  unfold modeBlock
  rw [h,← Matrix.transpose_apply (modeMat n ν g k) l j,modeMat_transpose]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
/-- **`H=K+εN₃H` in each real mode**: `H_k=modeMat_k+ε(N₃H)_k`. -/
theorem stiffness_realBlock (k : Face M) :
    realBlock (exactStiffness n M ν g ε) k=modeMat n ν g k+ε • realBlock (n3Stiff n M ν g ε) k := by
  have w := exact_stiffness_ward (n:=n) (M:=M) hν hg he
  ext l j
  have e := congrFun (congrFun (congrArg (fun A => modeBlock A k) w) l) j
  simp only [modeBlock_add,modeBlock_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    modeBlock_hartree] at e
  simp only [realBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [e]
  unfold n3Stiff
  simp [Complex.add_re,Complex.mul_re]

include hν hg he in
theorem realBlock_stiffness_eq (k : Face M) (l j : Fin (n+1)) :
    ((realBlock (exactStiffness n M ν g ε) k l j : ℝ) : ℂ)=modeBlock (exactStiffness n M ν g ε) k l j :=
  modeBlock_real (fun i k => stiffness_inv hν hg he i k) k l j

include hν hg he in
theorem realBlock_n3Stiff_eq (k : Face M) (l j : Fin (n+1)) :
    ((realBlock (n3Stiff n M ν g ε) k l j : ℝ) : ℂ)=modeBlock (n3Stiff n M ν g ε) k l j :=
  modeBlock_real (fun i k => n3Stiff_inv hν hg he i k) k l j

end Blocks

end
end SlabHeat3D.Bonded
