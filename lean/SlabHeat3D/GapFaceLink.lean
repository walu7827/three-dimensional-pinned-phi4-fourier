import SlabHeat3D.InnerBandE
import SlabHeat3D.GapFaceBlock

/-! # M3, Lemma gap-face: the blocks of `K_0` in the mode coordinates

Paper (technical.tex): "restrict the two normal angles in the exact
stiffness basis to `[θ_*,π-θ_*]` … The spacings and face amplitudes of
Lemma gap-face then give `‖K_0^{-1}E‖≤C_{θ_*}N`, `‖B_0K_0^{-1}E‖≤C_{θ_*}√N`."
Paper (Lemma gap-face): "In a transverse mode … each with a
four-dimensional real coordinate space (position or momentum on each leg).
In the Gaussian inner product the conservative part `K_0` is skew on it."

In energy coordinates `y=(Rq,p)` of a symmetric `R` the harmonic flow is
`ẏ=Ay`, `A=[[0,R],[-R,0]]`, and on quadratic coefficients `K_0Y=AᵀY+YA`.
In the mode coordinates of eigenvectors of `R` (eigenvalues `ω`) each pair
`(α,β)` carries a `2×2` block (position or momentum on each leg) on which
`K_0` acts by `liouBlock ω_α ω_β`. Parseval holds blockwise, and transverse
translation invariance kills the pairs of different transverse modes.
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix
open scoped Real Topology ComplexConjugate Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section blocks
variable {n M : ℕ} [NeZero M]

/-- The position (`0`) or momentum (`1`) coordinate of a site. -/
def leg (a : Fin 2) (s : Site n M) : SlabCoord (Site n M) := if a=0 then Sum.inl s else Sum.inr s

omit [NeZero M] in
theorem leg_zero (s : Site n M) : leg 0 s=Sum.inl s := rfl
omit [NeZero M] in
theorem leg_one (s : Site n M) : leg 1 s=Sum.inr s := rfl

theorem sum_legs (f : SlabCoord (Site n M) → ℝ) : ∑ i,f i=∑ a : Fin 2,∑ s,f (leg a s) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_two]
  rfl

/-- The `(a,b)` block of a coefficient matrix. -/
def pickBlock (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (a b : Fin 2) :
    Matrix (Site n M) (Site n M) ℝ := fun s t => Y (leg a s) (leg b t)

theorem hsN_pick_sq (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    hsN Y^2=∑ a,∑ b,hsN (pickBlock Y a b)^2 := by
  rw [hsN_sq,sum_legs]
  refine sum_congr rfl fun a _ => ?_
  have e (s : Site n M) : ∑ j,Y (leg a s) j^2=∑ b : Fin 2,∑ t,Y (leg a s) (leg b t)^2 :=
    sum_legs (fun j => Y (leg a s) j^2)
  simp only [hsN_sq,pickBlock,e]
  exact Finset.sum_comm

/-- The `2×2` mode block of `Y` on the pair `(α,β)`. -/
def blockCoef (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (α β : Face M × Fin (n+1)) : Fin 2 → Fin 2 → ℂ :=
  fun a b => modeCoef φ (pickBlock Y a b) α β

/-- **Parseval on the coefficient space.** -/
theorem block_parseval {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (M:ℝ)^4*hsN Y^2=∑ α : Face M × Fin (n+1),∑ β : Face M × Fin (n+1),∑ a : Fin 2,∑ b : Fin 2,
      ‖blockCoef φ Y α β a b‖^2 := by
  have e (a b : Fin 2) : (M:ℝ)^4*hsN (pickBlock Y a b)^2=∑ α,∑ β,‖blockCoef φ Y α β a b‖^2 := by
    rw [hsN_sq,← mode_parseval h]; rfl
  calc (M:ℝ)^4*hsN Y^2=∑ a : Fin 2,∑ b : Fin 2,(M:ℝ)^4*hsN (pickBlock Y a b)^2 := by
        rw [hsN_pick_sq,Finset.mul_sum]; simp only [Finset.mul_sum]
    _ = ∑ a : Fin 2,∑ b : Fin 2,∑ α : Face M × Fin (n+1),∑ β : Face M × Fin (n+1),
          ‖blockCoef φ Y α β a b‖^2 := by simp only [e]
    _ = ∑ a : Fin 2,∑ α : Face M × Fin (n+1),∑ b : Fin 2,∑ β : Face M × Fin (n+1),
          ‖blockCoef φ Y α β a b‖^2 := sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ α : Face M × Fin (n+1),∑ a : Fin 2,∑ b : Fin 2,∑ β : Face M × Fin (n+1),
          ‖blockCoef φ Y α β a b‖^2 := Finset.sum_comm
    _ = ∑ α : Face M × Fin (n+1),∑ a : Fin 2,∑ β : Face M × Fin (n+1),∑ b : Fin 2,
          ‖blockCoef φ Y α β a b‖^2 := sum_congr rfl fun α _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := sum_congr rfl fun α _ => Finset.sum_comm

/-! ### Linearity of the mode coefficients -/

theorem modeCoef_add (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z Z' : Matrix (Site n M) (Site n M) ℝ) :
    modeCoef φ (Z+Z')=modeCoef φ Z+modeCoef φ Z' := by
  have : complexStiffness (Z+Z')=complexStiffness Z+complexStiffness Z' := by
    ext i j; simp [complexStiffness]
  simp only [modeCoef,this,Matrix.mul_add,Matrix.add_mul]

theorem modeCoef_neg (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    modeCoef φ (-Z)=-modeCoef φ Z := by
  have : complexStiffness (-Z)=-complexStiffness Z := by
    ext i j; simp [complexStiffness]
  simp only [modeCoef,this,Matrix.mul_neg,Matrix.neg_mul]

theorem modeCoef_sub (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z Z' : Matrix (Site n M) (Site n M) ℝ) :
    modeCoef φ (Z-Z')=modeCoef φ Z-modeCoef φ Z' := by
  rw [sub_eq_add_neg,modeCoef_add,modeCoef_neg,← sub_eq_add_neg]

/-- An eigen-mode of a symmetric `R` on the left leg. -/
theorem modeCoef_left (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    (Z : Matrix (Site n M) (Site n M) ℝ) {α : Face M × Fin (n+1)} {x : ℝ}
    (hα : complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(x:ℂ) • modeVec (φ α.1 α.2) α.1) (β : Face M × Fin (n+1)) :
    modeCoef φ (R*Z) α β=x*modeCoef φ Z α β := by
  rw [modeCoef_apply,modeCoef_apply,cstiff_mul,← mulVec_mulVec,dotProduct_mulVec]
  have ch : (complexStiffness R)ᴴ=complexStiffness R := by
    ext i j; simp only [conjTranspose_apply,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,
      Complex.star_def,Complex.conj_ofReal]; rw [← transpose_apply R j i,hR]
  have lv : star (modeVec (φ α.1 α.2) α.1) ᵥ* complexStiffness R=(x:ℂ) • star (modeVec (φ α.1 α.2) α.1) := by
    rw [← ch,← star_mulVec,hα,star_smul]; congr 1; exact Complex.conj_ofReal x
  rw [lv,smul_dotProduct,smul_eq_mul]

/-- An eigen-mode of `R` on the right leg. -/
theorem modeCoef_right (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) {R : Matrix (Site n M) (Site n M) ℝ}
    (Z : Matrix (Site n M) (Site n M) ℝ) (α : Face M × Fin (n+1)) {β : Face M × Fin (n+1)} {y : ℝ}
    (hβ : complexStiffness R *ᵥ modeVec (φ β.1 β.2) β.1=(y:ℂ) • modeVec (φ β.1 β.2) β.1) :
    modeCoef φ (Z*R) α β=y*modeCoef φ Z α β := by
  rw [modeCoef_apply,modeCoef_apply,cstiff_mul,← mulVec_mulVec,hβ,mulVec_smul,dotProduct_smul,smul_eq_mul]

/-! ### The Liouville operator -/

/-- The generator `A=[[0,R],[-R,0]]` of the harmonic flow in energy coordinates. -/
def flowGen (R : Matrix (Site n M) (Site n M) ℝ) : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  fromBlocks 0 R (-R) 0

/-- **`K_0`** on quadratic coefficients: `Y ↦ AᵀY+YA`. -/
def liouv (R : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (flowGen R)ᵀ*Y+Y*flowGen R

theorem liouv_pick {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    pickBlock (liouv R Y) 0 0=-(R*pickBlock Y 1 0)-pickBlock Y 0 1*R ∧
    pickBlock (liouv R Y) 0 1=-(R*pickBlock Y 1 1)+pickBlock Y 0 0*R ∧
    pickBlock (liouv R Y) 1 0=R*pickBlock Y 0 0-pickBlock Y 1 1*R ∧
    pickBlock (liouv R Y) 1 1=R*pickBlock Y 0 1+pickBlock Y 1 0*R := by
  have hR' (s t : Site n M) : R t s=R s t := by rw [← transpose_apply R s t,hR]
  refine ⟨?_,?_,?_,?_⟩ <;> ext s t <;>
    simp only [pickBlock,liouv,flowGen,leg,Matrix.add_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.neg_apply,transpose_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,mul_zero,sum_const_zero,
      zero_add,add_zero,Fin.isValue,if_true,one_ne_zero,if_false,neg_mul,mul_neg,sum_neg_distrib,hR'] <;>
    ring_nf

/-- The complex version of `liouBlock`. -/
def liouBlockC (a b : ℝ) (X : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![![-a*X 1 0-b*X 0 1,-a*X 1 1+b*X 0 0],![a*X 0 0-b*X 1 1,a*X 0 1+b*X 1 0]]

theorem liouBlockC_re (a b : ℝ) (X : Fin 2 → Fin 2 → ℂ) :
    (fun i j => (liouBlockC a b X i j).re)=liouBlock a b (fun i j => (X i j).re) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouBlockC,liouBlock]

theorem liouBlockC_im (a b : ℝ) (X : Fin 2 → Fin 2 → ℂ) :
    (fun i j => (liouBlockC a b X i j).im)=liouBlock a b (fun i j => (X i j).im) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouBlockC,liouBlock]

/-- **`K_0` in the mode coordinates** is `liouBlock ω_α ω_β` on each pair. -/
theorem liouv_block {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    {ω : Face M × Fin (n+1) → ℝ}
    (eig : ∀ α : Face M × Fin (n+1),complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(ω α:ℂ) • modeVec (φ α.1 α.2) α.1)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (α β : Face M × Fin (n+1)) :
    blockCoef φ (liouv R Y) α β=liouBlockC (ω α) (ω β) (blockCoef φ Y α β) := by
  obtain ⟨h00,h01,h10,h11⟩ := liouv_pick hR Y
  have L (Z : Matrix (Site n M) (Site n M) ℝ) := modeCoef_left φ hR Z (eig α) β
  have Rr (Z : Matrix (Site n M) (Site n M) ℝ) := modeCoef_right φ Z α (eig β)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [blockCoef,liouBlockC,h00,h01,h10,h11,modeCoef_add,modeCoef_sub,modeCoef_neg,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,L,Rr,Fin.zero_eta,Fin.isValue,Fin.mk_one,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring

/-! ### Transverse translation invariance -/

theorem modeChar_comm (k x : Face M) : modeChar k x=modeChar x k := by
  simp only [modeChar,mul_comm]

theorem char_orth (k k' : Face M) :
    ∑ c : Face M,star (modeChar k c)*modeChar k' c=if k'=k then (M:ℂ)^2 else 0 := by
  rw [← char_complete k' k]
  exact sum_congr rfl fun c _ => by rw [modeChar_comm k c,modeChar_comm k' c,mul_comm]

/-- **Pairs of different transverse modes vanish** for a translation
invariant matrix. -/
theorem modeCoef_transl {Z : Matrix (Site n M) (Site n M) ℝ} (hZ : TranslInv Z)
    (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) {α β : Face M × Fin (n+1)} (h : α.1 ≠ β.1) :
    modeCoef φ Z α β=0 := by
  have M0 : (M:ℂ)^2 ≠ 0 := by
    have : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    exact pow_ne_zero 2 this
  have shift (c : Face M) : modeCoef φ Z α β=star (modeChar α.1 c)*modeChar β.1 c*modeCoef φ Z α β := by
    rw [modeCoef_apply]
    simp only [dotProduct,mulVec,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,Pi.star_apply,
      Finset.mul_sum]
    rw [← Equiv.sum_comp (translSite (n:=n) c)]
    refine sum_congr rfl fun s _ => ?_
    rw [← Equiv.sum_comp (translSite (n:=n) c)]
    refine sum_congr rfl fun t _ => ?_
    rw [hZ c s t]
    simp only [modeVec,translSite_apply,modeChar_add,star_mul',Complex.star_def,Complex.conj_ofReal]
    ring
  have tot : (M:ℂ)^2*modeCoef φ Z α β=(∑ c : Face M,star (modeChar α.1 c)*modeChar β.1 c)*modeCoef φ Z α β := by
    rw [Finset.sum_mul,Finset.sum_congr rfl fun c _ => (shift c).symm,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,ZMod.card,nsmul_eq_mul]
    push_cast; ring
  rw [char_orth,if_neg (Ne.symm h),zero_mul] at tot
  exact (mul_eq_zero.mp tot).resolve_left M0

end blocks

/-! ### Face rows in the mode coordinates -/

section face
variable {n M : ℕ} [NeZero M]

/-- A row isometry `W Wᴴ=c·1` preserves squared norms up to `c`. -/
theorem row_iso {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (W : Matrix A B ℂ) (c : ℝ)
    (hW : W*Wᴴ=(c:ℂ) • 1) (r : A → ℂ) : ∑ b,‖∑ a,r a*W a b‖^2=c*∑ a,‖r a‖^2 := by
  have e (a a' : A) : ∑ b,W a b*conj (W a' b)=(c:ℂ)*if a=a' then 1 else 0 := by
    have := congrFun (congrFun hW a) a'
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,Complex.star_def] at this
    rw [this]
  have key : ((∑ b,‖∑ a,r a*W a b‖^2 : ℝ) : ℂ)=(c:ℂ)*∑ a,((‖r a‖^2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj',map_sum,map_mul]
    calc ∑ b,(∑ a,r a*W a b)*∑ a',conj (r a')*conj (W a' b)
        = ∑ b,∑ a',∑ a,r a*W a b*(conj (r a')*conj (W a' b)) := by simp only [Finset.sum_mul,Finset.mul_sum]
      _ = ∑ b,∑ a,∑ a',r a*W a b*(conj (r a')*conj (W a' b)) := sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a,∑ b,∑ a',r a*W a b*(conj (r a')*conj (W a' b)) := Finset.sum_comm
      _ = ∑ a,∑ a',∑ b,r a*W a b*(conj (r a')*conj (W a' b)) := sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a,∑ a',r a*conj (r a')*∑ b,W a b*conj (W a' b) := by
          simp only [Finset.mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun b _ => by ring
      _ = (c:ℂ)*∑ a,r a*conj (r a) := by
          simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]
          refine sum_congr rfl fun a _ => ?_; ring
  exact_mod_cast key

/-- The character matrix `W_{x,k}=\overline{χ_k(x)}`. -/
def charW : Matrix (Face M) (Face M) ℂ := Matrix.of fun x k => star (modeChar k x)

theorem charW_apply (x k : Face M) : charW x k=star (modeChar k x) := rfl

theorem char_iso : charW (M:=M)*(charW (M:=M))ᴴ=(((M:ℝ)^2:ℝ):ℂ) • 1 := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,charW_apply,star_star,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  have := char_complete (M:=M) y x
  rw [show (∑ k : Face M,star (modeChar k x)*modeChar k y)=∑ k : Face M,modeChar k y*star (modeChar k x) from
    sum_congr rfl fun k _ => mul_comm _ _,this]
  push_cast
  by_cases hxy : x=y
  · subst hxy; simp
  · simp [hxy,Ne.symm hxy]

omit [NeZero M] in
/-- The columns of an orthonormal family of `n+1` vectors are orthonormal. -/
theorem col_orth {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (k : Face M) (i i' : Fin (n+1)) :
    ∑ j,φ k j i*φ k j i'=if i=i' then 1 else 0 := by
  let P : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun j i => φ k j i
  have h1 : P*Pᵀ=1 := by
    ext j l; simp only [P,Matrix.mul_apply,transpose_apply,Matrix.one_apply]; exact h k j l
  have h2 : Pᵀ*P=1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 i) i'
  simpa [P,Matrix.mul_apply,transpose_apply,Matrix.one_apply] using this

/-- **A face layer in the mode coordinates**: the squared rows of `Z` on
the layer `z` equal the squared face amplitudes `∑_j φ_j(z)Ẑ_{(k,j),β}`. -/
theorem face_layer {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (z : Fin (n+1)) (Z : Matrix (Site n M) (Site n M) ℝ) :
    (M:ℝ)^4*∑ x : Face M,∑ t,Z (z,x) t^2=
      ∑ k : Face M,∑ β : Face M × Fin (n+1),‖∑ j,(φ k j z:ℂ)*modeCoef φ Z (k,j) β‖^2 := by
  set v : Face M × Fin (n+1) → Site n M → ℂ := fun β => complexStiffness Z *ᵥ modeVec (φ β.1 β.2) β.1
  have sp (f : Site n M → ℂ) : ∑ s,f s=∑ i : Fin (n+1),∑ x : Face M,f (i,x) := Fintype.sum_prod_type f
  have s3 (k : Face M) (β : Face M × Fin (n+1)) :
      ∑ j,(φ k j z:ℂ)*modeCoef φ Z (k,j) β=∑ x,v β (z,x)*charW x k := by
    simp only [modeCoef_apply,dotProduct,Pi.star_apply,modeVec,star_mul',Complex.star_def,
      Complex.conj_ofReal,sp,Finset.mul_sum,charW_apply]
    rw [Finset.sum_comm]
    have co (i : Fin (n+1)) : ∑ j,(φ k j z:ℂ)*(φ k j i:ℂ)=if z=i then 1 else 0 := by
      simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,col_orth h k z i]
      split_ifs <;> simp
    calc ∑ i,∑ j,∑ x,(φ k j z:ℂ)*((φ k j i:ℂ)*conj (modeChar k x)*v β (i,x))
        = ∑ i,(∑ j,(φ k j z:ℂ)*(φ k j i:ℂ))*∑ x,conj (modeChar k x)*v β (i,x) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
      _ = ∑ x,v β (z,x)*conj (modeChar k x) := by
          simp only [co,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
          exact sum_congr rfl fun x _ => mul_comm _ _
  have rowx (x : Face M) : ∑ β,‖v β (z,x)‖^2=(M:ℝ)^2*∑ t,Z (z,x) t^2 := by
    have := row_iso (modeU φ) ((M:ℝ)^2) (by rw [modeU_complete h]; push_cast; rfl) (fun t => (Z (z,x) t:ℂ))
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at this
    rw [← this]
    refine sum_congr rfl fun β _ => ?_
    congr 2
  calc (M:ℝ)^4*∑ x : Face M,∑ t,Z (z,x) t^2=(M:ℝ)^2*∑ x : Face M,(M:ℝ)^2*∑ t,Z (z,x) t^2 := by
        rw [← Finset.mul_sum,← mul_assoc]; ring
    _ = (M:ℝ)^2*∑ β,∑ x : Face M,‖v β (z,x)‖^2 := by
        rw [Finset.sum_comm (f := fun β x => ‖v β (z,x)‖^2)]; simp only [rowx]
    _ = ∑ β,∑ k : Face M,‖∑ x,v β (z,x)*charW x k‖^2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun β _ => (row_iso _ _ char_iso (fun x => v β (z,x))).symm
    _ = _ := by
        rw [Finset.sum_comm]; simp only [s3]

end face

/-! ### Lemma gap-face on the transverse modes -/

section gapface
variable {n M : ℕ} [NeZero M]

/-- The two face layers. -/
def faceLayer (n : ℕ) : Fin 2 → Fin (n+1) := ![0,Fin.last n]

/-- The face momentum rows `∑_{f}∑_i Y_{p_f,i}^2`: `‖B_0Y‖²` up to the bath constant. -/
def faceSq (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : ℝ :=
  ∑ a : Face M,∑ i,(Y (Sum.inr (left a)) i^2+Y (Sum.inr (right a)) i^2)

theorem faceSq_layers (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    faceSq Y=∑ c : Fin 2,∑ b : Fin 2,∑ x : Face M,∑ t,pickBlock Y 1 b (faceLayer n c,x) t^2 := by
  simp only [faceSq,Finset.sum_add_distrib,Fin.sum_univ_two,faceLayer,Matrix.cons_val_zero,
    Matrix.cons_val_one,pickBlock,leg_one]
  have e (s : Site n M) : ∑ i,Y (Sum.inr s) i^2=∑ b : Fin 2,∑ t,Y (Sum.inr s) (leg b t)^2 :=
    sum_legs (fun i => Y (Sum.inr s) i^2)
  simp only [e,Fin.sum_univ_two,Finset.sum_add_distrib,left,right,leg_one]
  ring

theorem diag_sum_eq (f : Face M × Fin (n+1) → Face M × Fin (n+1) → ℝ) (h0 : ∀ α β,α.1 ≠ β.1 → f α β=0) :
    ∑ α,∑ β,f α β=∑ k : Face M,∑ j,∑ l,f (k,j) (k,l) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
  · intro k' _ hk'; exact sum_eq_zero fun l _ => h0 _ _ (Ne.symm hk')
  · simp

theorem diag_sum_le (f : Face M × Fin (n+1) → Face M × Fin (n+1) → ℝ) (hf : ∀ α β,0 ≤ f α β) :
    ∑ k : Face M,∑ j,∑ l,f (k,j) (k,l) ≤ ∑ α,∑ β,f α β := by
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k' => ∑ l,f (k,j) (k',l))
    (fun k' _ => sum_nonneg fun l _ => hf _ _) (mem_univ k)

theorem norm_sq_reim (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

/-- The real and imaginary parts of the mode blocks on the transverse mode `k`. -/
def reBlocks (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (k : Face M) : Fin (n+1) → Fin (n+1) → Fin 2 → Fin 2 → ℝ := fun j l a b => (blockCoef φ Y (k,j) (k,l) a b).re
def imBlocks (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (k : Face M) : Fin (n+1) → Fin (n+1) → Fin 2 → Fin 2 → ℝ := fun j l a b => (blockCoef φ Y (k,j) (k,l) a b).im

theorem pnorm_reim (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (k : Face M) : pnorm (reBlocks φ Y k)+pnorm (imBlocks φ Y k)=
      ∑ j,∑ l,∑ a,∑ b,‖blockCoef φ Y (k,j) (k,l) a b‖^2 := by
  simp only [pnorm,sq4,reBlocks,imBlocks,norm_sq_reim,Finset.sum_add_distrib]

theorem bnorm_reim (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (k : Face M) : bnorm (B0 (fun c j => φ k j (faceLayer n c)) (reBlocks φ Y k))+
      bnorm (B0 (fun c j => φ k j (faceLayer n c)) (imBlocks φ Y k))=
      ∑ c : Fin 2,∑ l,∑ b : Fin 2,‖∑ j,(φ k j (faceLayer n c):ℂ)*blockCoef φ Y (k,j) (k,l) 1 b‖^2 := by
  simp only [bnorm,B0,reBlocks,imBlocks,norm_sq_reim,Finset.sum_add_distrib,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]

theorem K0_reBlocks {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    {ω : Face M × Fin (n+1) → ℝ}
    (eig : ∀ α : Face M × Fin (n+1),complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(ω α:ℂ) • modeVec (φ α.1 α.2) α.1)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (k : Face M) :
    K0 (fun j => ω (k,j)) (reBlocks φ Y k)=reBlocks φ (liouv R Y) k ∧
      K0 (fun j => ω (k,j)) (imBlocks φ Y k)=imBlocks φ (liouv R Y) k := by
  constructor <;> funext j l
  · show liouBlock _ _ (fun a b => (blockCoef φ Y (k,j) (k,l) a b).re)=
      fun a b => (blockCoef φ (liouv R Y) (k,j) (k,l) a b).re
    rw [liouv_block hR eig,liouBlockC_re]
  · show liouBlock _ _ (fun a b => (blockCoef φ Y (k,j) (k,l) a b).im)=
      fun a b => (blockCoef φ (liouv R Y) (k,j) (k,l) a b).im
    rw [liouv_block hR eig,liouBlockC_im]

omit [NeZero M] in
theorem sum_reorder {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℝ) :
    ∑ c,∑ b,∑ k,∑ l,F c b k l=∑ k,∑ c,∑ l,∑ b,F c b k l :=
  calc _ = ∑ c,∑ k,∑ b,∑ l,F c b k l := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k,∑ c,∑ b,∑ l,F c b k l := Finset.sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Lemma gap-face on the coefficient space.** On coefficients whose mode
blocks live on equal transverse modes, opposite normal parity and both angles
in `[θ_*,π-θ_*]`: `‖Y‖ ≤ (πN/(cθ_*))‖K_0Y‖` and
`‖B_0Y‖² ≤ 4A²π²N/(cθ_*)²‖K_0Y‖²`, `N=n+1`. -/
theorem gap_face_modes {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0)
    {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R) {ω : Face M × Fin (n+1) → ℝ}
    (eig : ∀ α : Face M × Fin (n+1),complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(ω α:ℂ) • modeVec (φ α.1 α.2) α.1)
    {θ : Face M → Fin (n+1) → ℝ} {c A θs : ℝ} (hc : 0<c) (hθs : 0<θs) (hω : ∀ α,0 ≤ ω α)
    (gapc : ∀ k (j l : Fin (n+1)),c*(|((j:ℕ):ℝ)-(l:ℕ)| *min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*((n+1:ℕ):ℝ)-(j:ℕ)-(l:ℕ)))/
      ((n+1:ℕ):ℝ)^2 ≤ |ω (k,j)-ω (k,l)|)
    (up : ∀ k (j : Fin (n+1)),θ k j ≤ (((j:ℕ):ℝ)+1)*π/((n+1:ℕ):ℝ))
    (upπ : ∀ k (j : Fin (n+1)),π-θ k j ≤ 2*(((n+1:ℕ):ℝ)-(j:ℕ))*π/((n+1:ℕ):ℝ))
    (amp : ∀ k j,φ k j 0^2+φ k j (Fin.last n)^2 ≤ A^2/((n+1:ℕ):ℝ))
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (hY : ∀ α β : Face M × Fin (n+1),¬(α.1=β.1 ∧ Odd ((α.2:ℕ)+(β.2:ℕ)) ∧ θs ≤ θ α.1 α.2 ∧ θ α.1 α.2 ≤ π-θs ∧
      θs ≤ θ β.1 β.2 ∧ θ β.1 β.2 ≤ π-θs) → blockCoef φ Y α β=0) :
    hsN Y^2 ≤ (π*((n+1:ℕ):ℝ)/(c*θs))^2*hsN (liouv R Y)^2 ∧
      faceSq Y ≤ 4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2*hsN (liouv R Y)^2 := by
  classical
  have hX (k : Face M) (j l : Fin (n+1)) (e : ¬(Odd ((j:ℕ)+(l:ℕ)) ∧ θs ≤ θ k j ∧ θ k j ≤ π-θs ∧ θs ≤ θ k l ∧
      θ k l ≤ π-θs)) : blockCoef φ Y (k,j) (k,l)=0 := hY (k,j) (k,l) fun q => e q.2
  have blk (k : Face M) := fun (X : Fin (n+1) → Fin (n+1) → Fin 2 → Fin 2 → ℝ) (hX' : ∀ j l : Fin (n+1),
      ¬(Odd ((j:ℕ)+(l:ℕ)) ∧ θs ≤ θ k j ∧ θ k j ≤ π-θs ∧ θs ≤ θ k l ∧ θ k l ≤ π-θs) → X j l=0) =>
    gap_face_blocks (N:=n+1) (Nat.succ_pos n) (F:=Fin 2) (θ:=θ k) (ω:=fun j => ω (k,j)) hc hθs
      (fun j => hω (k,j)) (gapc k) (up k) (upπ k) (fun c j => φ k j (faceLayer n c))
      (fun j => by simpa [Fin.sum_univ_two,faceLayer] using amp k j) hX'
  have bre (k : Face M) := blk k (reBlocks φ Y k) fun j l e => by
    funext a b; simp [reBlocks,hX k j l e]
  have bim (k : Face M) := blk k (imBlocks φ Y k) fun j l e => by
    funext a b; simp [imBlocks,hX k j l e]
  have K0e (k : Face M) := K0_reBlocks (φ:=φ) hR eig Y k
  have Pk (k : Face M) : pnorm (reBlocks φ Y k)+pnorm (imBlocks φ Y k) ≤
      (π*((n+1:ℕ):ℝ)/(c*θs))^2*(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) := by
    rw [← (K0e k).1,← (K0e k).2,mul_add]; exact add_le_add (bre k).1 (bim k).1
  have Bk (k : Face M) : bnorm (B0 (fun c j => φ k j (faceLayer n c)) (reBlocks φ Y k))+
      bnorm (B0 (fun c j => φ k j (faceLayer n c)) (imBlocks φ Y k)) ≤
      4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2*(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) := by
    rw [← (K0e k).1,← (K0e k).2,mul_add]; exact add_le_add (bre k).2 (bim k).2
  have hY0 : (M:ℝ)^4*hsN Y^2=∑ k,(pnorm (reBlocks φ Y k)+pnorm (imBlocks φ Y k)) := by
    rw [block_parseval h,diag_sum_eq (fun α β => ∑ a,∑ b,‖blockCoef φ Y α β a b‖^2)
      (fun α β hab => by beta_reduce; rw [hY α β fun q => hab q.1]; simp)]
    simp only [pnorm_reim]
  have hK0 : ∑ k,(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) ≤
      (M:ℝ)^4*hsN (liouv R Y)^2 := by
    rw [block_parseval h]; simp only [pnorm_reim]
    exact diag_sum_le (fun α β => ∑ a,∑ b,‖blockCoef φ (liouv R Y) α β a b‖^2) fun α β =>
      sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
  have red (k : Face M) (c b : Fin 2) : ∑ β : Face M × Fin (n+1),‖∑ j,(φ k j (faceLayer n c):ℂ)*
      modeCoef φ (pickBlock Y 1 b) (k,j) β‖^2=
      ∑ l,‖∑ j,(φ k j (faceLayer n c):ℂ)*blockCoef φ Y (k,j) (k,l) 1 b‖^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
    · rfl
    · intro k' _ hk'
      refine sum_eq_zero fun l _ => ?_
      have z (j : Fin (n+1)) : modeCoef φ (pickBlock Y 1 b) (k,j) (k',l)=0 := by
        have := congrFun (congrFun (hY (k,j) (k',l) fun q => hk' q.1.symm) 1) b
        simpa [blockCoef] using this
      simp [z]
    · simp
  have hF : (M:ℝ)^4*faceSq Y=∑ k,(bnorm (B0 (fun c j => φ k j (faceLayer n c)) (reBlocks φ Y k))+
      bnorm (B0 (fun c j => φ k j (faceLayer n c)) (imBlocks φ Y k))) := by
    simp only [bnorm_reim]
    rw [faceSq_layers,Finset.mul_sum]
    have e1 : ∑ c : Fin 2,(M:ℝ)^4*∑ b : Fin 2,∑ x : Face M,∑ t,pickBlock Y 1 b (faceLayer n c,x) t^2=
        ∑ c : Fin 2,∑ b : Fin 2,∑ k : Face M,∑ l,
          ‖∑ j,(φ k j (faceLayer n c):ℂ)*blockCoef φ Y (k,j) (k,l) 1 b‖^2 := by
      refine sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [face_layer h (faceLayer n c) (pickBlock Y 1 b)]
      exact sum_congr rfl fun k _ => red k c b
    rw [e1]
    exact sum_reorder (fun c b k l => ‖∑ j,(φ k j (faceLayer n c):ℂ)*blockCoef φ Y (k,j) (k,l) 1 b‖^2)
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  constructor
  · refine le_of_mul_le_mul_left ?_ M4
    rw [hY0]
    calc _ ≤ ∑ k,(π*((n+1:ℕ):ℝ)/(c*θs))^2*(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) :=
          sum_le_sum fun k _ => Pk k
      _ = (π*((n+1:ℕ):ℝ)/(c*θs))^2*∑ k,(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) := by
          rw [Finset.mul_sum]
      _ ≤ (π*((n+1:ℕ):ℝ)/(c*θs))^2*((M:ℝ)^4*hsN (liouv R Y)^2) := mul_le_mul_of_nonneg_left hK0 (sq_nonneg _)
      _ = _ := by ring
  · have Cb0 : 0 ≤ 4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2 := by positivity
    refine le_of_mul_le_mul_left ?_ M4
    rw [hF]
    calc _ ≤ ∑ k,4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2*(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) :=
          sum_le_sum fun k _ => Bk k
      _ = 4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2*∑ k,(pnorm (reBlocks φ (liouv R Y) k)+pnorm (imBlocks φ (liouv R Y) k)) := by
          rw [Finset.mul_sum]
      _ ≤ 4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2*((M:ℝ)^4*hsN (liouv R Y)^2) := mul_le_mul_of_nonneg_left hK0 Cb0
      _ = _ := by ring

end gapface

end
end SlabHeat3D.EulerSum
