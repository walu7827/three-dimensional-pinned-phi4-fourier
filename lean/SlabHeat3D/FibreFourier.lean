import SlabHeat3D.FibreOpposite

/-! # M3, Lemma le:return-positive: Fourier calculus on the periodic grid

Paper (proof of Lemma le:return-positive): "At a fixed time `t` the
opposite-to-opposite compression consists of a multiplication and an
integral kernel."

To compute the return on the periodic grid in Fourier variables we use
the two-leg transform `mhat` of site matrices: translation-invariant
matrices act by their symbols (`GridSymbol`), products become one sum
over the intermediate wave vector, Hilbert–Schmidt pairings become
Parseval sums, and an entrywise product with a translation-invariant
kernel shifts the two wave vectors in opposite directions.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "V" => slabVolume n M
local notation "χ" => slabChar

theorem vol_ne : (V:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'

theorem char_add_wave (k l : SlabGrid n M) (x : I) : χ (k+l) x=χ k x*χ l x := by
  have f : faceCharacter (k.2+l.2) x.2=faceCharacter k.2 x.2*faceCharacter l.2 x.2 := by
    rw [face_character_symm,face_character_add,face_character_symm x.2,face_character_symm x.2]
  simp only [slabChar,Prod.fst_add,Prod.snd_add,f,add_mul,neg_add,AddChar.map_add_eq_mul]
  ring

theorem char_neg_wave (k : SlabGrid n M) (x : I) : χ (-k) x=χ k (-x) := bare_char_reverse k x

theorem char_sub_wave (k l : SlabGrid n M) (x : I) : χ (k-l) x=χ k x*χ l (-x) := by
  rw [sub_eq_add_neg,char_add_wave,char_neg_wave]

/-- Orthogonality over wave vectors. -/
theorem char_sum_wave (x y : I) : ∑ k : SlabGrid n M,χ k x*χ k (-y)=if x=y then (V:ℂ) else 0 := by
  simp_rw [←slab_char_add,slab_char_sum,←sub_eq_add_neg,sub_eq_zero]

/-- Orthogonality over sites. -/
theorem char_sum_site (k : SlabGrid n M) : ∑ x : I,χ k x=if k=0 then (V:ℂ) else 0 := by
  have := bare_dual_sum k 0
  simpa [char_neg_wave,show ∀ x : I,χ (0 : SlabGrid n M) x=1 from fun x => by simp [slabChar,faceCharacter]]
    using this

/-! ### Bilinear Parseval -/

/-- One-leg bilinear Parseval: no complex conjugation, opposite wave vectors. -/
theorem gt_parseval (a b : I → ℂ) :
    ∑ l,gridTransform a l*gridTransform b (-l)=(V:ℂ)*∑ z,a z*b z := by
  have e (l : SlabGrid n M) : gridTransform a l*gridTransform b (-l)=
      ∑ z,∑ w,(χ l z*χ l (-w))*(a z*b w) := by
    rw [gridTransform,gridTransform,sum_mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [char_neg_wave]; ring
  simp_rw [e]
  calc ∑ l,∑ z,∑ w,(χ l z*χ l (-w))*(a z*b w)
      = ∑ z,∑ w,(∑ l,χ l z*χ l (-w))*(a z*b w) := by
        rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [sum_comm]; simp only [sum_mul]
    _ = ∑ z,∑ w,(if z=w then (V:ℂ) else 0)*(a z*b w) := by simp_rw [char_sum_wave]
    _ = _ := by simp [ite_mul,mul_sum]

/-- Double inversion. -/
theorem mhat_inv (A : Matrix I I ℂ) (x y : I) :
    ∑ k,∑ q,χ k (-x)*χ q (-y)*mhat A k q=(V:ℂ)^2*A x y := by
  have h1 (k : SlabGrid n M) : ∑ q,χ q (-y)*mhat A k q=(V:ℂ)*gridTransform (fun x => A x y) k :=
    bare_grid_inversion (fun y => gridTransform (fun x => A x y) k) y
  calc ∑ k,∑ q,χ k (-x)*χ q (-y)*mhat A k q
      = ∑ k,χ k (-x)*((V:ℂ)*gridTransform (fun x => A x y) k) := by
        refine sum_congr rfl fun k _ => ?_; rw [←h1,mul_sum]
        exact sum_congr rfl fun q _ => by ring
    _ = (V:ℂ)*∑ k,χ k (-x)*gridTransform (fun x => A x y) k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [bare_grid_inversion (fun x => A x y) x]; ring

theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a,∑ b,∑ c,∑ d,f a b c d=∑ c,∑ d,∑ a,∑ b,f a b c d := by
  calc ∑ a,∑ b,∑ c,∑ d,f a b c d=∑ a,∑ c,∑ b,∑ d,f a b c d := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a,∑ c,∑ d,∑ b,f a b c d := sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c,∑ a,∑ d,∑ b,f a b c d := sum_comm
    _ = _ := sum_congr rfl fun c _ => sum_comm

theorem sum3_perm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : ∑ a,∑ b,∑ c,f a b c=∑ c,∑ b,∑ a,f a b c := by
  calc ∑ a,∑ b,∑ c,f a b c=∑ b,∑ a,∑ c,f a b c := sum_comm
    _ = ∑ b,∑ c,∑ a,f a b c := sum_congr rfl fun b _ => sum_comm
    _ = _ := sum_comm

/-- **Two-leg bilinear Parseval.** -/
theorem hs_parseval (A B : Matrix I I ℂ) :
    ∑ x,∑ y,A x y*B x y=(V:ℂ)⁻¹^2*∑ k,∑ q,mhat A k q*mhat B (-k) (-q) := by
  have v := vol_ne (n:=n) (M:=M)
  have e (k q : SlabGrid n M) : mhat B (-k) (-q)=∑ x,∑ y,χ k (-x)*χ q (-y)*B x y := by
    rw [mhat_eq,sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [char_neg_wave,char_neg_wave]; ring
  have r (x y : I) : ∑ k,∑ q,mhat A k q*(χ k (-x)*χ q (-y)*B x y)=(V:ℂ)^2*(A x y*B x y) := by
    rw [←mul_assoc,←mhat_inv,sum_mul]
    exact sum_congr rfl fun k _ => by rw [sum_mul]; exact sum_congr rfl fun q _ => by ring
  have t : ∑ k,∑ q,mhat A k q*mhat B (-k) (-q)=(V:ℂ)^2*∑ x,∑ y,A x y*B x y := by
    simp_rw [e,mul_sum]
    rw [sum4_comm]
    simp_rw [r]
  rw [t,←mul_assoc,←mul_pow,inv_mul_cancel₀ v,one_pow,one_mul]

/-- **The product formula.** -/
theorem mhat_mul (A B : Matrix I I ℂ) (k q : SlabGrid n M) :
    mhat (A*B) k q=(V:ℂ)⁻¹*∑ l,mhat A k l*mhat B (-l) q := by
  have v := vol_ne (n:=n) (M:=M)
  set a : I → ℂ := fun z => gridTransform (fun x => A x z) k
  set b : I → ℂ := fun z => gridTransform (fun y => B z y) q
  have e1 (l : SlabGrid n M) : mhat A k l=gridTransform a l := rfl
  have e2 (l : SlabGrid n M) : mhat B (-l) q=gridTransform b (-l) := by
    rw [mhat_eq]; simp only [b,gridTransform,mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [e1,e2]
  rw [gt_parseval,←mul_assoc,inv_mul_cancel₀ v,one_mul,mhat_eq]
  simp only [a,b,gridTransform,Matrix.mul_apply,mul_sum,sum_mul]
  refine (sum_congr rfl fun y _ => sum_comm).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-! ### Translation-invariant matrices -/

/-- `C` acts on grid transforms as multiplication by `c`. -/
def GridSymbol (C : Matrix I I ℂ) (c : SlabGrid n M → ℂ) : Prop :=
  ∀ v k,gridTransform (C *ᵥ v) k=c k*gridTransform v k

theorem symbol_entry {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c) (x y : I) :
    C x y=(V:ℂ)⁻¹*∑ m,χ m (-x+y)*c m := by
  have v := vol_ne (n:=n) (M:=M)
  have e (k : SlabGrid n M) : gridTransform (fun x => C x y) k=c k*χ k y := by
    have := h (Pi.single y 1) k
    rw [mulVec_single_one] at this
    have s : gridTransform (Pi.single y 1 : I → ℂ) k=χ k y := by simp [gridTransform,Pi.single_apply]
    rw [s] at this; exact this
  have inv := bare_grid_inversion (fun x => C x y) x
  simp_rw [e] at inv
  rw [eq_inv_mul_iff_mul_eq₀ v,←inv]
  exact sum_congr rfl fun m _ => by rw [slab_char_add]; ring

theorem symbol_of_entry {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ}
    (h : ∀ x y,C x y=(V:ℂ)⁻¹*∑ m,χ m (-x+y)*c m) : GridSymbol C c := by
  have v := vol_ne (n:=n) (M:=M)
  intro w k
  have e : gridTransform (C *ᵥ w) k=
      ∑ x,∑ y,∑ m,((V:ℂ)⁻¹*(χ k x*χ m (-x)))*(c m*(χ m y*w y)) := by
    simp only [gridTransform,mulVec,dotProduct,h,mul_sum,sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun m _ => ?_
    rw [slab_char_add]; ring
  have f (m : SlabGrid n M) : ∑ x,∑ y,((V:ℂ)⁻¹*(χ k x*χ m (-x)))*(c m*(χ m y*w y))=
      (V:ℂ)⁻¹*(if k=m then (V:ℂ) else 0)*(c m*gridTransform w m) := by
    rw [←sum_mul_sum,←mul_sum,bare_dual_sum,←mul_sum]; rfl
  rw [e,(sum_congr rfl fun x _ => sum_comm).trans sum_comm]
  simp_rw [f,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  field_simp

theorem symbol_tr {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c) :
    GridSymbol Cᵀ (fun k => c (-k)) := by
  apply symbol_of_entry
  intro x y
  rw [transpose_apply,symbol_entry h,←Equiv.sum_comp (Equiv.neg (SlabGrid n M))]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply,char_neg_wave]
  congr 2; abel

theorem symbol_mul {C D : Matrix I I ℂ} {c d : SlabGrid n M → ℂ} (hc : GridSymbol C c)
    (hd : GridSymbol D d) : GridSymbol (C*D) (fun k => c k*d k) := by
  intro v k
  rw [←mulVec_mulVec,hc,hd,mul_assoc]

theorem symbol_one : GridSymbol (1 : Matrix I I ℂ) (fun _ => 1) := by
  intro v k; simp

theorem mhat_sym_left {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c)
    (A : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (C*A) k q=c k*mhat A k q := by
  have e (y : I) : gridTransform (fun x => (C*A) x y) k=c k*gridTransform (fun x => A x y) k := by
    have := h (fun x => A x y) k
    rwa [show C *ᵥ (fun x => A x y)=fun x => (C*A) x y by funext x; simp [mulVec,dotProduct,Matrix.mul_apply]]
      at this
  simp only [mhat,gridTransform2,e]
  unfold gridTransform; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem mhat_sym_right {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c)
    (A : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (A*C) k q=c (-q)*mhat A k q := by
  rw [←transpose_transpose (A*C),mhat_tr,transpose_mul,mhat_sym_left (symbol_tr h),mhat_tr]

theorem mhat_one (k q : SlabGrid n M) : mhat (1 : Matrix I I ℂ) k q=if q=-k then (V:ℂ) else 0 := by
  rw [mhat_eq]
  simp only [one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [←char_add_wave,char_sum_site,add_eq_zero_iff_eq_neg]

theorem mhat_symbol {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c) (k q : SlabGrid n M) :
    mhat C k q=if q=-k then (V:ℂ)*c k else 0 := by
  rw [←mul_one C,mhat_sym_left h,mhat_one]
  split_ifs <;> ring

/-- The two-leg transform of the entrywise conjugate. -/
theorem mhat_conj (A : Matrix I I ℂ) (k q : SlabGrid n M) :
    mhat (A.map conj) k q=conj (mhat A (-k) (-q)) := by
  simp only [mhat_eq,map_sum,map_mul,map_apply,slab_char_conj,char_neg_wave,neg_neg]

/-- **An entrywise product with a translation-invariant kernel.** -/
theorem hs_kernel {K : Matrix I I ℂ} {w : SlabGrid n M → ℂ} (hK : GridSymbol K w) (A B : Matrix I I ℂ) :
    ∑ x,∑ y,K x y*A x y*B x y=
      (V:ℂ)⁻¹^3*∑ m,w m*∑ k,∑ q,mhat A (k-m) (q+m)*mhat B (-k) (-q) := by
  set A' : SlabGrid n M → Matrix I I ℂ := fun m => of fun x y => χ m (-x+y)*A x y
  have e (m k q : SlabGrid n M) : mhat (A' m) k q=mhat A (k-m) (q+m) := by
    simp only [mhat_eq,A',of_apply]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [char_sub_wave,char_add_wave,slab_char_add]; ring
  have p (m : SlabGrid n M) := hs_parseval (A' m) B
  simp_rw [e] at p
  simp_rw [symbol_entry hK]
  have sw : ∀ f : I → I → SlabGrid n M → ℂ,∑ x,∑ y,∑ m,f x y m=∑ m,∑ x,∑ y,f x y m :=
    fun f => (sum_congr rfl fun x _ => sum_comm).trans sum_comm
  calc ∑ x,∑ y,(V:ℂ)⁻¹*(∑ m,χ m (-x+y)*w m)*A x y*B x y
      = ∑ x,∑ y,∑ m,(V:ℂ)⁻¹*(w m*(A' m x y*B x y)) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [A',of_apply,mul_sum,sum_mul]
        exact sum_congr rfl fun m _ => by ring
    _ = (V:ℂ)⁻¹*∑ m,w m*∑ x,∑ y,A' m x y*B x y := by rw [sw]; simp only [mul_sum]
    _ = _ := by
        simp_rw [p]; rw [mul_sum,mul_sum]
        exact sum_congr rfl fun m _ => by ring

/-! ### Blocks of the return form -/

/-- The site block `(a,b)` of a phase-space matrix. -/
def blk (a b : Bool) (P : Matrix J J ℝ) : Matrix I I ℝ := of fun i j => P (energyIndex a i) (energyIndex b j)

theorem pick_block (a b : Bool) (P : Matrix J J ℝ) : pick205 a*P*(pick205 b)ᵀ=blk a b P := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,blk,of_apply,Fintype.sum_sum_type,pick205,Sum.elim_inl,
    Sum.elim_inr]
  cases a <;> cases b <;> simp [Matrix.one_apply,ite_mul,energyIndex]

/-- The transposed rotation `E`. -/
abbrev rotT (ν t : ℝ) : Matrix J J ℝ := (bareRotation ν t : Matrix J J ℝ)ᵀ

/-- The position correlation `Z=U⁻¹E₁₁U⁻¹`. -/
abbrev zLine (ν t : ℝ) : Matrix I I ℝ := line205 (bareRoot ν n M)⁻¹ (rotT ν t)

/-- **The return form in site blocks.** Positions are read by `U⁻¹`,
momenta directly. -/
theorem bare_form_blocks {ν : ℝ} (p : 0<ν) (t : ℝ) (X Y : Matrix J J ℝ) :
    bareForm ν t X Y=
      24*hsIn (cube205 ν t) (blk true true (Xᵀ*rotT ν t*Y))+
      72*hsIn ((zLine ν t ⊙ zLine ν t) ⊙ ((bareRoot ν n M)⁻¹*blk false true (rotT ν t*Y)))
        (blk true false (Xᵀ*rotT ν t)*(bareRoot ν n M)⁻¹) := by
  obtain ⟨-,-,s⟩ := bare_inverse_id (n:=n) (M:=M) p
  obtain ⟨hF,hT⟩ := rows205 (n:=n) (M:=M) (bareRoot ν n M)⁻¹
  set E := (bareRotation ν t : Matrix J J ℝ)ᵀ
  set Ui := (bareRoot ν n M)⁻¹
  have a1 : (pick205 true : Matrix I J ℝ)*Xᵀ*E*Y*(pick205 true)ᵀ=blk true true (Xᵀ*E*Y) := by
    rw [←pick_block]; simp only [Matrix.mul_assoc]
  have a2 : Ui*(pick205 false : Matrix I J ℝ)*E*Y*(pick205 true)ᵀ=Ui*blk false true (E*Y) := by
    rw [←pick_block]; simp only [Matrix.mul_assoc]
  have a3 : (pick205 true : Matrix I J ℝ)*Xᵀ*E*(Ui*(pick205 false : Matrix I J ℝ))ᵀ=blk true false (Xᵀ*E)*Ui := by
    rw [←pick_block,transpose_mul,s]; simp only [Matrix.mul_assoc]
  have z : posZ (Ui*(pick205 false : Matrix I J ℝ)) E=zLine ν t := by rw [←hF]; rfl
  unfold bareForm retForm
  rw [hF,hT,a1,a2,a3,z]
  rfl

/-! ### Symbols of the rotation blocks -/

theorem polar_flow_entries (ν t : ℝ) (z : PacketPoint) :
    barePolarFlow ν t z false false=(Real.cos (t*bareFrequency ν z):ℂ) ∧
    barePolarFlow ν t z false true=(Real.sin (t*bareFrequency ν z):ℂ) ∧
    barePolarFlow ν t z true false=-(Real.sin (t*bareFrequency ν z):ℂ) ∧
    barePolarFlow ν t z true true=(Real.cos (t*bareFrequency ν z):ℂ) := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  have r2 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  simp only [barePolarFlow,polarSymbol,Fintype.sum_bool,energyPolar,lineRate,waveSign,if_true,
    Bool.false_eq_true,if_false,map_div₀,Complex.conj_ofReal,map_one,map_neg,Complex.conj_I,
    Complex.ofReal_cos,Complex.ofReal_sin,Complex.cos,Complex.sin]
  push_cast
  have e2 : (Real.sqrt 2:ℂ)^2=2 := by rw [sq]; exact e
  refine ⟨?_,?_,?_,?_⟩ <;> (field_simp; rw [e2]; ring_nf; try (rw [Complex.I_sq]; ring_nf))

/-- The dispersion on the grid is even. -/
theorem gridFreq_neg (ν : ℝ) (k : SlabGrid n M) : gridFreq ν (-k)=gridFreq ν k := by
  unfold gridFreq; rw [bare_grid_reverse,reverse_frequency]

theorem gridFreq_pos {ν : ℝ} (p : 0<ν) (k : SlabGrid n M) : 0<gridFreq ν k := bare_frequency_pos p _

/-- The block `(a,b)` of the rotation acts by `barePolarFlow`. -/
theorem rot_block_symbol {ν : ℝ} (p : 0<ν) (t : ℝ) (a b : Bool) :
    GridSymbol (complexStiffness (blk a b (bareRotation ν t : Matrix J J ℝ)))
      (fun k => barePolarFlow ν t (gridPoint 0 k) a b) := by
  apply symbol_of_entry
  intro x y
  have h := bare_action_entry (bare_action_flow (n:=n) (M:=M) p 0 t) a b x y
  simp only [bareGridLine] at h
  change ((bareRotation ν t : Matrix J J ℝ) (energyIndex a x) (energyIndex b y):ℂ)=_
  rw [show ((bareRotation ν t : Matrix J J ℝ) (energyIndex a x) (energyIndex b y):ℂ)=
    complexStiffness (bareRotation ν t) (energyIndex a x) (energyIndex b y) from rfl,h,div_eq_inv_mul]
  simp_rw [bare_flow_polar p]

theorem blk_tr (a b : Bool) (A : Matrix J J ℝ) : blk a b Aᵀ=(blk b a A)ᵀ := rfl

theorem cs_tr {ι : Type*} (A : Matrix ι ι ℝ) : complexStiffness Aᵀ=(complexStiffness A)ᵀ := rfl

/-- The blocks of `E=Rᵀ`. -/
theorem rotT_symbol {ν : ℝ} (p : 0<ν) (t : ℝ) (a b : Bool) :
    GridSymbol (complexStiffness (blk a b (rotT (n:=n) (M:=M) ν t)))
      (fun k => barePolarFlow ν t (gridPoint 0 k) b a) := by
  have h := symbol_tr (rot_block_symbol (n:=n) (M:=M) p t b a)
  rw [blk_tr,cs_tr]
  convert h using 2 with k
  rw [bare_grid_reverse]
  simp only [barePolarFlow,reverse_frequency]

/-! ### Matrices commuting with the rotation and their complex form -/

/-- Real block matrices `[[a,b],[-b,a]]`. -/
def IsCplx (A : Matrix J J ℝ) : Prop := blk true true A=blk false false A ∧ blk true false A=-blk false true A

/-- Their complex form `a-ib`. -/
def cplx (A : Matrix J J ℝ) : Matrix I I ℂ := joinC (blk false false A) (blk false true A)

theorem blk_mul (a b : Bool) (A B : Matrix J J ℝ) :
    blk a b (A*B)=blk a false A*blk false b B+blk a true A*blk true b B := by
  ext i j
  cases a <;> cases b <;> simp [blk,Matrix.mul_apply,Fintype.sum_sum_type,energyIndex]

theorem cs_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    complexStiffness (A*B)=complexStiffness A*complexStiffness B := Matrix.map_mul

theorem cs_add {ι : Type*} (A B : Matrix ι ι ℝ) :
    complexStiffness (A+B)=complexStiffness A+complexStiffness B := Matrix.map_add _ (by simp) _ _

theorem cs_neg {ι : Type*} (A : Matrix ι ι ℝ) : complexStiffness (-A)=-complexStiffness A := by
  ext; simp [complexStiffness]

theorem cs_sub {ι : Type*} (A B : Matrix ι ι ℝ) :
    complexStiffness (A-B)=complexStiffness A-complexStiffness B := by
  ext; simp [complexStiffness]

theorem joinC_eq (S R : Matrix I I ℝ) : joinC S R=complexStiffness S-Complex.I • complexStiffness R := by
  ext; simp [joinC,complexStiffness]

theorem cplx_mul {A B : Matrix J J ℝ} (hA : IsCplx A) (hB : IsCplx B) :
    IsCplx (A*B) ∧ cplx (A*B)=cplx A*cplx B := by
  obtain ⟨a1,a2⟩ := hA; obtain ⟨b1,b2⟩ := hB
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [blk_mul,blk_mul,a1,a2,b1,b2]; noncomm_ring
  · rw [blk_mul,blk_mul,a1,a2,b1,b2]; noncomm_ring
  · simp only [cplx,joinC_eq,blk_mul,b1,b2,cs_add,cs_mul,cs_neg,Matrix.mul_neg,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    match_scalars <;> (ring_nf; try simp [Complex.I_sq])

theorem cplx_tr {A : Matrix J J ℝ} (hA : IsCplx A) : IsCplx Aᵀ ∧ cplx Aᵀ=((cplx A).map conj)ᵀ := by
  obtain ⟨a1,a2⟩ := hA
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [blk_tr,blk_tr,a1]
  · rw [blk_tr,blk_tr,a2,transpose_neg,neg_neg]
  · ext x y
    simp only [cplx,joinC,blk_tr,a2,of_apply,transpose_apply,map_apply,Matrix.neg_apply,map_sub,map_mul,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring

theorem cs_ff {C : Matrix J J ℝ} :
    complexStiffness (blk false false C)=(2:ℂ)⁻¹ • (cplx C+(cplx C).map conj) := by
  ext x y
  simp only [cplx,joinC,complexStiffness,map_apply,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofRealHom_eq_coe]
  ring

theorem cs_ft {C : Matrix J J ℝ} :
    complexStiffness (blk false true C)=(Complex.I/2) • (cplx C-(cplx C).map conj) := by
  ext x y
  simp only [cplx,joinC,complexStiffness,map_apply,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofRealHom_eq_coe]
  ring_nf; rw [Complex.I_sq]; ring

theorem blk_fromBlocks (A B C D : Matrix I I ℝ) :
    blk false false (fromBlocks A B C D)=A ∧ blk false true (fromBlocks A B C D)=B ∧
    blk true false (fromBlocks A B C D)=C ∧ blk true true (fromBlocks A B C D)=D := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;> simp [blk,energyIndex]

theorem opp_cplx (X : Matrix J J ℝ) :
    IsCplx (oppPart X) ∧ cplx (oppPart X)=joinC (symPart X) (rotPart X) := by
  obtain ⟨a,b,c,d⟩ := blk_fromBlocks (symPart X) (rotPart X) (-rotPart X) (symPart X)
  exact ⟨⟨by rw [oppPart,d,a],by rw [oppPart,c,b]⟩,by rw [cplx,oppPart,a,b]⟩

theorem opp_tr {X : Matrix J J ℝ} (s : Xᵀ=X) : (oppPart X)ᵀ=oppPart X := by
  obtain ⟨a,b⟩ := opp_symm s
  rw [oppPart,fromBlocks_transpose,a,transpose_neg,b,neg_neg]

/-! ### Symbol calculus -/

theorem symbol_unique {C D : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (hC : GridSymbol C c)
    (hD : GridSymbol D c) : C=D := by
  ext x y; rw [symbol_entry hC,symbol_entry hD]

theorem symbol_neg {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (h : GridSymbol C c) :
    GridSymbol (-C) (fun k => -c k) := by
  apply symbol_of_entry; intro x y
  rw [Matrix.neg_apply,symbol_entry h]; simp [sum_neg_distrib]

theorem symbol_sub {C D : Matrix I I ℂ} {c d : SlabGrid n M → ℂ} (hc : GridSymbol C c)
    (hd : GridSymbol D d) : GridSymbol (C-D) (fun k => c k-d k) := by
  apply symbol_of_entry; intro x y
  rw [Matrix.sub_apply,symbol_entry hc,symbol_entry hd,←mul_sub,←sum_sub_distrib]
  simp only [mul_sub]

theorem symbol_smul {C : Matrix I I ℂ} {c : SlabGrid n M → ℂ} (a : ℂ) (h : GridSymbol C c) :
    GridSymbol (a • C) (fun k => a*c k) := by
  apply symbol_of_entry; intro x y
  rw [Matrix.smul_apply,symbol_entry h,smul_eq_mul,mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem cs_inj {ι : Type*} {A B : Matrix ι ι ℝ} (h : complexStiffness A=complexStiffness B) : A=B := by
  ext x y
  have := congrFun (congrFun h x) y
  simp only [complexStiffness,map_apply,Complex.ofRealHom_eq_coe,Complex.ofReal_inj] at this
  exact this

/-- The rotation commutes with the polarization structure. -/
theorem rot_cplx {ν : ℝ} (p : 0<ν) (t : ℝ) : IsCplx (bareRotation ν t : Matrix J J ℝ) := by
  have r (a b : Bool) := rot_block_symbol (n:=n) (M:=M) p t a b
  refine ⟨cs_inj (symbol_unique (r true true) ?_),cs_inj ?_⟩
  · simp only [(polar_flow_entries ν t _).2.2.2]
    simpa only [(polar_flow_entries ν t _).1] using r false false
  · rw [cs_neg]
    refine symbol_unique (r true false) ?_
    simp only [(polar_flow_entries ν t _).2.2.1]
    simpa only [(polar_flow_entries ν t _).2.1] using symbol_neg (r false true)

/-- The complex symbol of `E=Rᵀ` is `e^{itΩ}`. -/
def eSym (ν t : ℝ) (k : SlabGrid n M) : ℂ := Complex.exp (Complex.I*(t*gridFreq ν k))

theorem eSym_neg (ν t : ℝ) (k : SlabGrid n M) : eSym ν t (-k)=eSym ν t k := by
  rw [eSym,eSym,gridFreq_neg]

theorem rotT_cplx {ν : ℝ} (p : 0<ν) (t : ℝ) :
    IsCplx (rotT (n:=n) (M:=M) ν t) ∧ GridSymbol (cplx (rotT (n:=n) (M:=M) ν t)) (eSym ν t) := by
  refine ⟨(cplx_tr (rot_cplx p t)).1,?_⟩
  have h := symbol_sub (rotT_symbol (n:=n) (M:=M) p t false false)
    (symbol_smul Complex.I (rotT_symbol (n:=n) (M:=M) p t false true))
  rw [cplx,joinC_eq]
  convert h using 2 with k
  rw [(polar_flow_entries ν t _).1,(polar_flow_entries ν t _).2.2.1,eSym,gridFreq,
    show Complex.I*((t:ℂ)*(bareFrequency ν (gridPoint 0 k):ℂ))=((t*bareFrequency ν (gridPoint 0 k):ℝ):ℂ)*Complex.I by
      push_cast; ring,Complex.exp_mul_I]
  push_cast; ring

theorem cube_symbol {ν : ℝ} (p : 0<ν) (t : ℝ) :
    GridSymbol (complexStiffness (cube205 (n:=n) (M:=M) ν t)) (gridCube205 ν t) :=
  fun v k => grid_cube205 p t v k

/-- Real Hilbert–Schmidt pairings through complex entries. -/
theorem hsIn_re (A : Matrix I I ℝ) (P : Matrix J J ℝ) :
    hsIn A (blk false false P)=(∑ x,∑ y,complexStiffness A x y*cplx P x y).re := by
  simp only [hsIn,Complex.re_sum,cplx,joinC,blk,complexStiffness,map_apply,of_apply,
    Complex.ofRealHom_eq_coe]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [Complex.mul_re]

/-- **Multiplication part of the return in Fourier variables.** On
opposite-polarization parts the common-site pairing of the return is the
multiplier `ĥ_t(q)e^{itΩ(k)}` on the two-leg coefficients. -/
theorem mult_fourier {ν : ℝ} (p : 0<ν) (t : ℝ) {X Y : Matrix J J ℝ} (sX : Xᵀ=X) :
    hsIn (cube205 ν t) (blk true true ((oppPart X)ᵀ*rotT ν t*oppPart Y))=
      ((V:ℂ)⁻¹^2*∑ k,∑ q,gridCube205 ν t q*eSym ν t k*conj (pol X k q)*pol Y k q).re := by
  have v := vol_ne (n:=n) (M:=M)
  obtain ⟨hE,sE⟩ := rotT_cplx (n:=n) (M:=M) p t
  obtain ⟨hX,cX⟩ := opp_cplx X
  obtain ⟨hY,cY⟩ := opp_cplx Y
  rw [opp_tr sX]
  obtain ⟨h1,c1⟩ := cplx_mul hX hE
  obtain ⟨h2,c2⟩ := cplx_mul h1 hY
  rw [h2.1,hsIn_re,hs_parseval,c2,c1,cX,cY]
  have cj (k q : SlabGrid n M) : conj (pol X k q)=pol X (-q) (-k) := by
    rw [←pol_conj sX,mhat_conj,Complex.conj_conj]; rfl
  have m (q : SlabGrid n M) :
      mhat (joinC (symPart X) (rotPart X)*cplx (rotT ν t)*joinC (symPart Y) (rotPart Y)) (-q) q=
        (V:ℂ)⁻¹*∑ k,eSym ν t k*conj (pol X k q)*pol Y k q := by
    rw [mhat_mul]; congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun l => ?_
    rw [Equiv.neg_apply,mhat_sym_right sE,cj,neg_neg]; rfl
  congr 1
  simp only [mhat_symbol (cube_symbol p t),ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,neg_neg,m]
  simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  field_simp

/-! ### Translation-invariant kernels -/

theorem kernel_symbol (g : I → ℂ) :
    GridSymbol (of fun x y => g (-x+y)) (fun k => ∑ z,χ k (-z)*g z) := by
  intro v k
  change gridTransform (fun x => ∑ y,g (-x+y)*v y) k=_
  unfold gridTransform
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul,←Equiv.sum_comp ((Equiv.neg I).trans (Equiv.addRight y))
    (fun z => χ k (-z)*g z*(χ k y*v y))]
  apply sum_congr rfl
  intro x _
  change χ k x*(g (-x+y)*v y)=χ k (-(-x+y))*g (-x+y)*(χ k y*v y)
  rw [show χ k x=χ k (-(-x+y))*χ k y by rw [←slab_char_add]; congr 1; abel]
  ring

/-- The symbol of `Z⊙Z`. -/
def sqSym (ν t : ℝ) (m : SlabGrid n M) : ℂ := ∑ z : I,χ m (-z)*bareGridLine 0 (link205 ν t) z^2

theorem zz_symbol {ν : ℝ} (p : 0<ν) (t : ℝ) :
    GridSymbol (complexStiffness (zLine (n:=n) (M:=M) ν t ⊙ zLine ν t)) (sqSym ν t) := by
  have e : complexStiffness (zLine (n:=n) (M:=M) ν t ⊙ zLine ν t)=
      of fun x y => bareGridLine 0 (link205 ν t) (-x+y)^2 := by
    ext x y
    have g := grid_line205 (n:=n) (M:=M) p t x y
    change ((zLine (n:=n) (M:=M) ν t x y*zLine (n:=n) (M:=M) ν t x y:ℝ):ℂ)=_
    rw [Complex.ofReal_mul,of_apply,sq]
    change (line205 (bareRoot ν n M)⁻¹ (bareRotation ν t)ᵀ x y:ℂ)*(line205 (bareRoot ν n M)⁻¹ (bareRotation ν t)ᵀ x y:ℂ)=_
    rw [g]
  rw [e]
  have k := kernel_symbol (n:=n) (M:=M) (fun z => bareGridLine 0 (link205 ν t) z^2)
  exact k

theorem rinv_symbol {ν : ℝ} (p : 0<ν) :
    GridSymbol (complexStiffness (bareRoot ν n M)⁻¹) (fun k => (gridFreq ν k:ℂ)⁻¹) := by
  obtain ⟨a,b,-⟩ := bare_inverse_id (n:=n) (M:=M) p
  intro v k
  have h := root_transform p (complexStiffness (bareRoot ν n M)⁻¹ *ᵥ v) k
  rw [mulVec_mulVec,←cs_mul,b,show complexStiffness (1 : Matrix I I ℝ)=1 by
    ext x y; simp [complexStiffness,Matrix.one_apply],one_mulVec] at h
  have w : (gridFreq ν k:ℂ)≠0 := by exact_mod_cast (gridFreq_pos p k).ne'
  rw [h]; field_simp

/-! ### The cross part of the return -/

theorem hsIn_cs (P Q : Matrix I I ℝ) :
    (hsIn P Q:ℂ)=∑ x,∑ y,complexStiffness P x y*complexStiffness Q x y := by
  simp [hsIn,complexStiffness]

theorem mhat_neg (A : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (-A) k q=-mhat A k q := by
  simp only [mhat_eq,Matrix.neg_apply,mul_neg,sum_neg_distrib]

theorem mhat_ft (P : Matrix J J ℝ) (a b : SlabGrid n M) :
    mhat (complexStiffness (blk false true P)) a b=
      Complex.I/2*(mhat (cplx P) a b-conj (mhat (cplx P) (-a) (-b))) := by
  rw [cs_ft,mhat_smul,mhat_sub,mhat_conj]

theorem pol_cj {Y : Matrix J J ℝ} (s : Yᵀ=Y) (k q : SlabGrid n M) : conj (pol Y k q)=pol Y (-q) (-k) := by
  rw [←pol_conj s,mhat_conj,Complex.conj_conj]; rfl

/-- The input leg of the cross part. -/
theorem hat_in {ν : ℝ} (p : 0<ν) (t : ℝ) {Y : Matrix J J ℝ} (sY : Yᵀ=Y) (a b : SlabGrid n M) :
    mhat (complexStiffness ((bareRoot ν n M)⁻¹*blk false true (rotT ν t*oppPart Y))) a b=
      (gridFreq ν a:ℂ)⁻¹*(Complex.I/2)*
        (eSym ν t a*pol Y a b-conj (eSym ν t a)*pol Y b a) := by
  obtain ⟨hE,sE⟩ := rotT_cplx (n:=n) (M:=M) p t
  obtain ⟨hY,cY⟩ := opp_cplx Y
  have c := (cplx_mul hE hY).2
  rw [cs_mul,mhat_sym_left (rinv_symbol p),mhat_ft,c,cY,mhat_sym_left sE,mhat_sym_left sE,map_mul,
    eSym_neg]
  have e1 : conj (mhat (joinC (symPart Y) (rotPart Y)) (-a) (-b))=pol Y b a := by
    rw [show mhat (joinC (symPart Y) (rotPart Y)) (-a) (-b)=pol Y (-a) (-b) from rfl,pol_cj sY,neg_neg,neg_neg]
  rw [e1]; unfold pol; ring

/-- The output leg of the cross part. -/
theorem hat_out {ν : ℝ} (p : 0<ν) (t : ℝ) {X : Matrix J J ℝ} (sX : Xᵀ=X) (a b : SlabGrid n M) :
    mhat (complexStiffness (blk true false ((oppPart X)ᵀ*rotT ν t)*(bareRoot ν n M)⁻¹)) (-a) (-b)=
      (gridFreq ν b:ℂ)⁻¹*(Complex.I/2)*
        conj (eSym ν t b*pol X a b-conj (eSym ν t b)*pol X b a) := by
  obtain ⟨hE,sE⟩ := rotT_cplx (n:=n) (M:=M) p t
  obtain ⟨hX,cX⟩ := opp_cplx X
  rw [opp_tr sX]
  obtain ⟨h,c⟩ := cplx_mul hX hE
  rw [cs_mul,mhat_sym_right (rinv_symbol p),h.2,cs_neg,mhat_neg,mhat_ft,c,cX,mhat_sym_right sE,
    mhat_sym_right sE,neg_neg,neg_neg,eSym_neg]
  have e1 : mhat (joinC (symPart X) (rotPart X)) (-a) (-b)=conj (pol X b a) := by rw [pol_cj sX]; rfl
  have e2 : mhat (joinC (symPart X) (rotPart X)) a b=pol X a b := rfl
  rw [e1,e2]
  simp only [map_mul,map_sub,Complex.conj_conj]
  ring_nf

/-- **Cross part of the return in Fourier variables.** The kernel `Z⊙Z`
acts by its symbol `sqSym`, shifting the two legs by `∓m`. -/
theorem cross_fourier {ν : ℝ} (p : 0<ν) (t : ℝ) {X Y : Matrix J J ℝ} (sX : Xᵀ=X) (sY : Yᵀ=Y) :
    hsIn ((zLine ν t ⊙ zLine ν t) ⊙ ((bareRoot ν n M)⁻¹*blk false true (rotT ν t*oppPart Y)))
        (blk true false ((oppPart X)ᵀ*rotT ν t)*(bareRoot ν n M)⁻¹)=
      (-(4:ℂ)⁻¹*(V:ℂ)⁻¹^3*∑ m,sqSym ν t m*∑ k,∑ q,
        (gridFreq ν (k-m):ℂ)⁻¹*(gridFreq ν q:ℂ)⁻¹*
          (eSym ν t (k-m)*pol Y (k-m) (q+m)-conj (eSym ν t (k-m))*pol Y (q+m) (k-m))*
          conj (eSym ν t q*pol X k q-conj (eSym ν t q)*pol X q k)).re := by
  rw [←Complex.ofReal_re (hsIn _ _),hsIn_cs]
  congr 1
  have h : ∀ x y,complexStiffness ((zLine (n:=n) (M:=M) ν t ⊙ zLine ν t) ⊙
      ((bareRoot ν n M)⁻¹*blk false true (rotT ν t*oppPart Y))) x y=
      complexStiffness (zLine (n:=n) (M:=M) ν t ⊙ zLine ν t) x y*
        complexStiffness ((bareRoot ν n M)⁻¹*blk false true (rotT ν t*oppPart Y)) x y := by
    intro x y; simp [complexStiffness]
  simp_rw [h]
  rw [hs_kernel (zz_symbol p t)]
  simp_rw [hat_in p t sY,hat_out p t sX,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  ring_nf; rw [Complex.I_sq]; ring

/-- **The bare periodic return on opposite-polarization parts, in Fourier
variables** (proof of Lemma le:return-positive, first sentence): a
multiplication by `ĥ_t(q)e^{itΩ(k)}` and an integral kernel with symbol
`sqSym`, both acting on the two-leg coefficients `pol`. -/
theorem bare_form_fourier {ν : ℝ} (p : 0<ν) (t : ℝ) {X Y : Matrix J J ℝ} (sX : Xᵀ=X) (sY : Yᵀ=Y) :
    bareForm ν t (oppPart X) (oppPart Y)=
      24*((V:ℂ)⁻¹^2*∑ k,∑ q,gridCube205 ν t q*eSym ν t k*conj (pol X k q)*pol Y k q).re+
      72*(-(4:ℂ)⁻¹*(V:ℂ)⁻¹^3*∑ m,sqSym ν t m*∑ k,∑ q,
        (gridFreq ν (k-m):ℂ)⁻¹*(gridFreq ν q:ℂ)⁻¹*
          (eSym ν t (k-m)*pol Y (k-m) (q+m)-conj (eSym ν t (k-m))*pol Y (q+m) (k-m))*
          conj (eSym ν t q*pol X k q-conj (eSym ν t q)*pol X q k)).re := by
  rw [bare_form_blocks p,mult_fourier p t sX,cross_fourier p t sX sY]
