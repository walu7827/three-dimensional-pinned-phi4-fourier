import SlabHeat3D.TransverseWeakComplex
import SlabHeat3D.HarmonicColumn
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # M3, Lemma st-symbol: transverse Fourier modes of the harmonic stiffness

Paper (stability.tex): "Fix a real transverse mode. Then the harmonic
stiffness is `K=aI+P`"; at the end of the proof of Lemma st-symbol:
"Averaging over the modes gives `V^{(0)}_{00} ≥ 3/121`."

On the transverse torus `(ℤ/M)²` the characters
`w_k(x)=ψ(k_1x_1)ψ(k_2x_2)` diagonalize the transverse Laplacian with
eigenvalue `τ_k=4-2cos(2πk_1/M)-2cos(2πk_2/M)`, and the free normal
Laplacian is `2I+P`. Hence the layer coefficients of `K^{-1}` in mode `k`
are `((ν²+gτ_k+2g)I+gP)^{-1}`, and the single-site variance of the
harmonic slab is the mode average
`(K^{-1})_{(l,y),(j,y)}=M^{-2}Σ_k((ν²+gτ_k+2g)I+gP)^{-1}_{lj}`.
-/

namespace SlabHeat3D
open Matrix Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ}

/-! ### The free normal Laplacian is `2I+P` -/

theorem freeNormal_path (f : Fin (n+1) → ℝ) (l : Fin (n+1)) :
    freeNormal f l=2*f l+(pathMatrix (n+1) *ᵥ f) l := by
  set y : ℤ → ℝ := fun m => if m<0 then f 0 else if h : m ≤ n then f ⟨m.toNat,by omega⟩ else f (Fin.last n)
  have yv (j : Fin (n+1)) : y ((j:ℕ):ℤ)=f j := by
    have := j.isLt
    simp only [y]; rw [if_neg (by omega),dif_pos (by omega)]; congr 1
  have hl : y (-1)=y 0 := by
    have := yv 0; simp only [Fin.val_zero,Nat.cast_zero] at this
    rw [this]; simp [y]
  have hr : y ((n+1:ℕ):ℤ)=y (((n+1:ℕ):ℤ)-1) := by
    have := yv (Fin.last n); simp only [Fin.val_last] at this
    rw [show (((n+1:ℕ):ℤ)-1)=((n:ℕ):ℤ) by push_cast; ring,this]
    simp only [y]; rw [if_neg (by omega),dif_neg (by omega)]
  have sv : slabVec (n+1) y=f := by funext j; simp only [slabVec]; exact yv j
  have pm := pathMatrix_mulVec y hl hr l
  rw [sv] at pm
  rw [pm]
  set d : Fin n → ℝ := fun r => f r.succ-f r.castSucc
  have A : (∑ r : Fin n,if r.succ=l then d r else 0)=f l-y ((l:ℤ)-1) := by
    by_cases h0 : (l:ℕ)=0
    · rw [sum_eq_zero fun r _ => if_neg (by intro h; rw [← h] at h0; simp at h0)]
      have l0 : l=0 := Fin.ext h0
      subst l0; simp only [Fin.val_zero,Nat.cast_zero,zero_sub]; rw [hl,← yv 0]; simp
    · have hl1 : (l:ℕ)-1<n := by have := l.isLt; omega
      rw [sum_eq_single ⟨(l:ℕ)-1,hl1⟩]
      · rw [if_pos (by ext; simp; omega)]
        simp only [d]
        have e : (((l:ℕ):ℤ)-1)=((((⟨(l:ℕ)-1,hl1⟩ : Fin n).castSucc : Fin (n+1)):ℕ):ℤ) := by
          simp; omega
        rw [e,yv]; congr 2; ext; simp; omega
      · intro r _ hr; rw [if_neg]; intro h; apply hr; ext; simp
        have := congrArg Fin.val h; simp at this; omega
      · simp
  have B : (∑ r : Fin n,if r.castSucc=l then d r else 0)=y ((l:ℤ)+1)-f l := by
    by_cases h0 : (l:ℕ)=n
    · rw [sum_eq_zero fun r _ => if_neg (by
        intro h; have := congrArg Fin.val h; simp at this; have := r.isLt; omega)]
      have l0 : l=Fin.last n := Fin.ext h0
      subst l0
      have := yv (Fin.last n); simp only [Fin.val_last] at this
      rw [show (((Fin.last n:Fin (n+1)):ℕ):ℤ)+1=((n+1:ℕ):ℤ) by simp,hr,
        show (((n+1:ℕ):ℤ)-1)=((n:ℕ):ℤ) by push_cast; ring,this]; ring
    · have hl1 : (l:ℕ)<n := by have := l.isLt; omega
      rw [sum_eq_single ⟨(l:ℕ),hl1⟩]
      · rw [if_pos (by ext; simp)]
        simp only [d]
        have e : (((l:ℕ):ℤ)+1)=((((⟨(l:ℕ),hl1⟩ : Fin n).succ : Fin (n+1)):ℕ):ℤ) := by simp
        rw [e,yv]; rfl
      · intro r _ hr; rw [if_neg]; intro h; apply hr; ext; simp
        have := congrArg Fin.val h; simp at this; omega
      · simp
  rw [freeNormal,sum_sub_distrib,A,B]
  ring

/-- The complex version, by real and imaginary parts. -/
theorem freeNormal_path_complex (f : Fin (n+1) → ℂ) (l : Fin (n+1)) :
    freeNormal f l=2*f l+∑ j,(pathMatrix (n+1) l j:ℂ)*f j := by
  have re := freeNormal_path (fun j => (f j).re) l
  have im := freeNormal_path (fun j => (f j).im) l
  apply Complex.ext
  · simp only [freeNormal,Complex.re_sum,Complex.sub_re,apply_ite Complex.re,Complex.zero_re] at re ⊢
    rw [re]; simp [Matrix.mulVec,dotProduct,Complex.mul_re]
  · simp only [freeNormal,Complex.im_sum,Complex.sub_im,apply_ite Complex.im,Complex.zero_im] at im ⊢
    rw [im]; simp [Matrix.mulVec,dotProduct,Complex.mul_im]

/-! ### Transverse characters -/

variable [NeZero M]
local notation "ψ" => (ZMod.stdAddChar (N:=M))

/-- `w_k(x)=ψ(k_1x_1)ψ(k_2x_2)`. -/
def modeChar (k x : Face M) : ℂ := ψ (k.1*x.1)*ψ (k.2*x.2)

theorem modeChar_add (k x z : Face M) : modeChar k (x+z)=modeChar k x*modeChar k z := by
  simp only [modeChar,Prod.fst_add,Prod.snd_add,mul_add,AddChar.map_add_eq_mul]; ring

theorem modeChar_zero (k : Face M) : modeChar k 0=1 := by simp [modeChar]

theorem modeChar_neg_mul (k y : Face M) : modeChar k (-y)*modeChar k y=1 := by
  rw [← modeChar_add,neg_add_cancel,modeChar_zero]

/-- **Orthogonality**: `Σ_kw_k(z)=M²δ_{z0}`. -/
theorem modeChar_sum (z : Face M) : (∑ k : Face M,modeChar k z)=if z=0 then (M:ℂ)^2 else 0 := by
  simp only [modeChar]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul]
  rw [AddChar.sum_mulShift z.2 (ZMod.isPrimitive_stdAddChar M),
    AddChar.sum_mulShift z.1 (ZMod.isPrimitive_stdAddChar M)]
  simp only [ZMod.card]
  by_cases h : z=0
  · subst h; simp; ring
  · rw [if_neg h]
    rcases (not_and_or.mp (fun hh : z.1=0 ∧ z.2=0 => h (Prod.ext hh.1 hh.2))) with h1|h1
    · simp [h1]
    · simp [h1]

theorem stdAddChar_cos (a : ZMod M) :
    ψ a+ψ (-a)=((2*Real.cos (2*Real.pi*(a.val:ℝ)/M):ℝ):ℂ) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,ZMod.toCircle_apply,← Complex.exp_neg]
  push_cast
  rw [Complex.cos,show (2*(Real.pi:ℂ)*Complex.I*(a.val:ℂ)/(M:ℂ))=(2*Real.pi*a.val/M)*Complex.I by ring,
    show -((2*(Real.pi:ℂ)*a.val/M)*Complex.I)=-(2*Real.pi*a.val/M)*Complex.I by ring]
  ring

/-- The transverse eigenvalue `τ_k=4-2cos(2πk_1/M)-2cos(2πk_2/M)`. -/
def transEig (k : Face M) : ℝ :=
  4-2*Real.cos (2*Real.pi*(k.1.val:ℝ)/M)-2*Real.cos (2*Real.pi*(k.2.val:ℝ)/M)

omit [NeZero M] in
theorem transEig_range (k : Face M) : 0 ≤ transEig k ∧ transEig k ≤ 8 := by
  unfold transEig
  constructor <;> nlinarith [Real.cos_le_one (2*Real.pi*(k.1.val:ℝ)/M),Real.cos_le_one (2*Real.pi*(k.2.val:ℝ)/M),
    Real.neg_one_le_cos (2*Real.pi*(k.1.val:ℝ)/M),Real.neg_one_le_cos (2*Real.pi*(k.2.val:ℝ)/M)]

/-- One transverse direction. -/
theorem trans_diff (k : Face M) (e : Face M) (q : Face M → ℝ) :
    (∑ x : Face M,(modeChar k (x+e)-modeChar k x)*((q (x+e)-q x:ℝ):ℂ))=
      (2-modeChar k e-modeChar k (-e))*∑ x,modeChar k x*(q x:ℂ) := by
  have s1 : (∑ x : Face M,modeChar k (x+e)*(q (x+e):ℂ))=∑ x,modeChar k x*(q x:ℂ) :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => modeChar k x*(q x:ℂ))
  have s2 : (∑ x : Face M,modeChar k x*(q (x+e):ℂ))=modeChar k (-e)*∑ x,modeChar k x*(q x:ℂ) := by
    have t : (∑ x : Face M,modeChar k x*(q (x+e):ℂ))=
        ∑ x : Face M,(fun y => modeChar k (y+-e)*(q y:ℂ)) (Equiv.addRight e x) := by
      refine sum_congr rfl fun x _ => ?_; simp
    rw [t,Equiv.sum_comp (Equiv.addRight e) (fun y => modeChar k (y+-e)*(q y:ℂ)),mul_sum]
    refine sum_congr rfl fun x _ => ?_; rw [modeChar_add]; ring
  have s3 : (∑ x : Face M,modeChar k (x+e)*(q x:ℂ))=modeChar k e*∑ x,modeChar k x*(q x:ℂ) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [modeChar_add]; ring
  have : (∑ x : Face M,(modeChar k (x+e)-modeChar k x)*((q (x+e)-q x:ℝ):ℂ))=
      (∑ x : Face M,modeChar k (x+e)*(q (x+e):ℂ))-(∑ x : Face M,modeChar k (x+e)*(q x:ℂ))-
      (∑ x : Face M,modeChar k x*(q (x+e):ℂ))+∑ x,modeChar k x*(q x:ℂ) := by
    simp only [← sum_sub_distrib,← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_; push_cast; ring
  rw [this,s1,s2,s3]; ring

theorem modeChar_e1 (k : Face M) : modeChar k ((1,0):Face M)+modeChar k (-((1,0):Face M))=
    ((2*Real.cos (2*Real.pi*(k.1.val:ℝ)/M):ℝ):ℂ) := by
  simp only [modeChar,Prod.neg_mk,neg_zero,mul_zero,AddChar.map_zero_eq_one,mul_one,mul_neg]
  exact stdAddChar_cos k.1

theorem modeChar_e2 (k : Face M) : modeChar k ((0,1):Face M)+modeChar k (-((0,1):Face M))=
    ((2*Real.cos (2*Real.pi*(k.2.val:ℝ)/M):ℝ):ℂ) := by
  simp only [modeChar,Prod.neg_mk,neg_zero,mul_zero,AddChar.map_zero_eq_one,one_mul,mul_one,mul_neg]
  exact stdAddChar_cos k.2

/-! ### The mode matrices -/

/-- `(ν²+gτ_k+2g)I+gP`. -/
def modeMat (n : ℕ) (ν g : ℝ) (k : Face M) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (ν^2+g*transEig k+2*g) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+g • pathMatrix (n+1)

/-- **Layer action in a mode**: the `w_k`-coefficients of `Kq` are
`modeMat_k` applied to those of `q`. -/
theorem mode_layer_action (ν g : ℝ) (k : Face M) (q : Field n M) (l : Fin (n+1)) :
    complexLayerPair (modeChar k) (hartreeMatrix ν g 0 (0 : Field n M) *ᵥ q) l=
      ∑ j,(modeMat n ν g k l j:ℂ)*complexLayerPair (modeChar k) q j := by
  have h := complex_layer_stiffness ν g 0 (0 : Fin (n+1) → ℝ) (modeChar k) q l
  have e0 : hartreeMatrix ν g 0 (fun i : Site n M => (0 : Fin (n+1) → ℝ) i.1)=hartreeMatrix ν g 0 (0 : Field n M) := rfl
  rw [e0] at h
  rw [h,freeNormal_path_complex]
  have sY : (∑ x : Face M,(modeChar k (shiftY x)-modeChar k x)*((q (l,shiftY x)-q (l,x):ℝ):ℂ))=
      (2-modeChar k ((1,0):Face M)-modeChar k (-((1,0):Face M)))*complexLayerPair (modeChar k) q l := by
    have e : ∀ x : Face M,shiftY x=x+((1,0):Face M) := fun x => Prod.ext (by simp [shiftY]) (by simp [shiftY])
    simp only [e]; exact trans_diff k ((1,0):Face M) (fun x => q (l,x))
  have sZ : (∑ x : Face M,(modeChar k (shiftZ x)-modeChar k x)*((q (l,shiftZ x)-q (l,x):ℝ):ℂ))=
      (2-modeChar k ((0,1):Face M)-modeChar k (-((0,1):Face M)))*complexLayerPair (modeChar k) q l := by
    have e : ∀ x : Face M,shiftZ x=x+((0,1):Face M) := fun x => Prod.ext (by simp [shiftZ]) (by simp [shiftZ])
    simp only [e]; exact trans_diff k ((0,1):Face M) (fun x => q (l,x))
  rw [sY,sZ]
  have c1 := modeChar_e1 k; have c2 := modeChar_e2 k
  simp only [modeMat,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Complex.ofReal_add,
    Complex.ofReal_mul,add_mul,sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,if_true,transEig]
  have dg (c : ℝ) : (∑ x,((if l=x then c else 0:ℝ):ℂ)*complexLayerPair (modeChar k) q x)=
      c*complexLayerPair (modeChar k) q l := by
    rw [sum_eq_single l (fun b _ hb => by rw [if_neg (Ne.symm hb)]; simp) (by simp)]; simp
  rw [dg]
  push_cast at c1 c2 ⊢
  rw [show ∑ j,(g:ℂ)*(pathMatrix (n+1) l j:ℂ)*complexLayerPair (modeChar k) q j=
    (g:ℂ)*∑ j,(pathMatrix (n+1) l j:ℂ)*complexLayerPair (modeChar k) q j by rw [mul_sum]; simp only [mul_assoc]]
  linear_combination (-(g:ℂ)*complexLayerPair (modeChar k) q l)*(c1+c2)

/-! ### The harmonic Green function as a mode average -/

section green
variable {ν g : ℝ} (hν : 0<ν) (hg : 0 ≤ g)

include hν hg in
theorem harmonic_mul_inv :
    hartreeMatrix ν g 0 (0 : Field n M)*(hartreeMatrix ν g 0 (0 : Field n M))⁻¹=1 := by
  have p := physical_hartree_posDef hν hg le_rfl (v:=(0 : Field n M)) (fun _ => le_rfl)
  exact Matrix.mul_nonsing_inv _ ((hartreeMatrix ν g 0 (0 : Field n M)).isUnit_iff_isUnit_det.mp p.isUnit)

/-- The `w_k`-coefficients of the column `(j,y)` of `K^{-1}`. -/
def greenCoeff (ν g : ℝ) (k : Face M) (j : Fin (n+1)) (y : Face M) : Fin (n+1) → ℂ :=
  complexLayerPair (modeChar k) (fun i => (hartreeMatrix ν g 0 (0 : Field n M))⁻¹ i (j,y))

include hν hg in
theorem greenCoeff_eq (k : Face M) (j : Fin (n+1)) (y : Face M) (l : Fin (n+1)) :
    ∑ m,(modeMat n ν g k l m:ℂ)*greenCoeff ν g k j y m=if l=j then modeChar k y else 0 := by
  have h := mode_layer_action ν g k (fun i => (hartreeMatrix ν g 0 (0 : Field n M))⁻¹ i (j,y)) l
  rw [← greenCoeff] at h
  rw [← h]
  have col : (hartreeMatrix ν g 0 (0 : Field n M) *ᵥ fun i => (hartreeMatrix ν g 0 (0 : Field n M))⁻¹ i (j,y))=
      fun i => (1 : Matrix (Site n M) (Site n M) ℝ) i (j,y) := by
    funext i; rw [← harmonic_mul_inv hν hg]; rfl
  rw [col]
  simp only [complexLayerPair,Matrix.one_apply,Prod.mk.injEq]
  by_cases hl : l=j
  · subst hl; rw [sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]; simp
  · rw [if_neg hl]; refine sum_eq_zero fun x _ => ?_; simp [hl]

/-- The complexified mode matrix. -/
def modeMatC (n : ℕ) (ν g : ℝ) (k : Face M) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (modeMat n ν g k).map Complex.ofRealHom

include hν hg in
/-- **Each mode matrix is invertible**, and its complex inverse is the
complexified real inverse. -/
theorem modeMat_inv (k : Face M) :
    IsUnit (modeMat n ν g k).det ∧
      modeMatC n ν g k*(modeMat n ν g k)⁻¹.map Complex.ofRealHom=1 := by
  set B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun l j => greenCoeff ν g k j 0 l
  have hB : modeMatC n ν g k*B=1 := by
    ext l j
    rw [Matrix.mul_apply]
    have := greenCoeff_eq hν hg k j 0 l
    rw [modeChar_zero] at this
    simp only [modeMatC,Matrix.map_apply,Complex.ofRealHom_eq_coe,B]
    rw [this,Matrix.one_apply]
  have u := Matrix.isUnit_det_of_right_inverse hB
  have dr : (modeMatC n ν g k).det=((modeMat n ν g k).det:ℂ) :=
    (RingHom.map_det Complex.ofRealHom (modeMat n ν g k)).symm
  have ur : IsUnit (modeMat n ν g k).det := by
    rw [dr] at u
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h,Complex.ofReal_zero] at u; exact not_isUnit_zero u
  refine ⟨ur,?_⟩
  rw [modeMatC,← Matrix.map_mul,Matrix.mul_nonsing_inv _ ur]
  exact Matrix.map_one _ (map_zero _) (map_one _)

include hν hg in
theorem greenCoeff_formula (k : Face M) (j : Fin (n+1)) (y : Face M) (l : Fin (n+1)) :
    greenCoeff ν g k j y l=modeChar k y*((modeMat n ν g k)⁻¹ l j:ℂ) := by
  obtain ⟨_,hR⟩ := modeMat_inv hν hg (n:=n) k
  have hL := Matrix.mul_eq_one_comm.mp hR
  have hp : modeMatC n ν g k *ᵥ greenCoeff ν g k j y=Pi.single j (modeChar k y) := by
    funext l'
    have := greenCoeff_eq hν hg k j y l'
    simp only [Matrix.mulVec,dotProduct,modeMatC,Matrix.map_apply,Complex.ofRealHom_eq_coe]
    rw [this,Pi.single_apply]
  have := congrArg (fun v => ((modeMat n ν g k)⁻¹.map Complex.ofRealHom) *ᵥ v) hp
  simp only [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec] at this
  rw [this]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Complex.ofRealHom_eq_coe,Pi.single_apply,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,if_true]
  ring

include hν hg in
/-- **The harmonic Green function is the mode average**:
`M²(K^{-1})_{(l,x),(j,y)}=Σ_kw_k(y-x)(modeMat_k^{-1})_{lj}`. -/
theorem harmonic_green_modes (l j : Fin (n+1)) (x y : Face M) :
    ((M:ℂ)^2)*((hartreeMatrix ν g 0 (0 : Field n M))⁻¹ (l,x) (j,y):ℂ)=
      ∑ k : Face M,modeChar k (y-x)*((modeMat n ν g k)⁻¹ l j:ℂ) := by
  have e (k : Face M) : modeChar k (-x)*greenCoeff ν g k j y l=modeChar k (y-x)*((modeMat n ν g k)⁻¹ l j:ℂ) := by
    rw [greenCoeff_formula hν hg,← mul_assoc,← modeChar_add,sub_eq_add_neg,add_comm y]
  simp_rw [← e]
  simp only [greenCoeff,complexLayerPair,mul_sum]
  rw [sum_comm]
  have o (x' : Face M) : (∑ k : Face M,modeChar k (-x)*(modeChar k x'*
      ((hartreeMatrix ν g 0 (0 : Field n M))⁻¹ (l,x') (j,y):ℂ)))=
      (if x'+-x=0 then (M:ℂ)^2 else 0)*((hartreeMatrix ν g 0 (0 : Field n M))⁻¹ (l,x') (j,y):ℂ) := by
    rw [← modeChar_sum,sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [modeChar_add]; ring
  simp_rw [o]
  rw [sum_eq_single x (fun b _ hb => by rw [if_neg (by intro h; apply hb; rw [← sub_eq_add_neg] at h; exact sub_eq_zero.mp h)]; simp)
    (by simp)]
  simp

include hν hg in
/-- **Single-site variance of the harmonic slab**:
`(K^{-1})_{(l,y),(l,y)}=M^{-2}Σ_k(modeMat_k^{-1})_{ll}`. -/
theorem harmonic_site_modes (l j : Fin (n+1)) (y : Face M) :
    (hartreeMatrix ν g 0 (0 : Field n M))⁻¹ (l,y) (j,y)=
      (1/(M:ℝ)^2)*∑ k : Face M,(modeMat n ν g k)⁻¹ l j := by
  have h := harmonic_green_modes hν hg l j y y
  simp only [sub_self,modeChar_zero,one_mul] at h
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h2 : (M:ℝ)^2*(hartreeMatrix ν g 0 (0 : Field n M))⁻¹ (l,y) (j,y)=
      ∑ k : Face M,(modeMat n ν g k)⁻¹ l j := by
    apply Complex.ofReal_injective; push_cast; exact h
  rw [← h2]; field_simp

end green

end
end SlabHeat3D
