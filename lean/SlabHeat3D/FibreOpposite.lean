import SlabHeat3D.FibreTruncate
import SlabHeat3D.FibreGrid
import SlabHeat3D.BareMultiplier
import SlabHeat3D.CrossTimeForm

/-! # M3, Lemma le:fibre: opposite polarizations on the periodic grid

Paper (proof of Lemma le:fibre): "Same polarizations have frequency sum at
least two, so their norm tends to zero. … With the unit Fourier basis and
`e_s=(1,-is)/√2`, set `f_p(k)=√(NM²)a_p(k)` for the opposite-polarization
Hessian entry … which gives the norm identity, and `(J₁+J₂)u=o(1)` gives
the second."

In position and momentum blocks `Y=[[A,B],[C,D]]` the opposite
polarization part is `[[S,R],[-R,S]]` with `S=(A+D)/2`, `R=(B-C)/2`, and
its entry on `e_+⊗e_-` is the two-leg grid transform of the complex site
matrix `W=S-iR`, called `pol Y k q` here. The part of equal
polarizations is the rest; `J₁+J₂` multiplies it by a frequency sum
`≥2ν` and multiplies `pol Y` by `i(Ω(k)-Ω(q))`.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "V" => slabVolume n M

/-- The dispersion on the grid. -/
def gridFreq (ν : ℝ) (k : SlabGrid n M) : ℝ := bareFrequency ν (gridPoint 0 k)

theorem gridFreq_ge {ν : ℝ} (p : 0<ν) (k : SlabGrid n M) : ν≤gridFreq ν k := frequency_ge p _

section transform
variable {ν : ℝ}

/-- `V` acts on a grid transform by the dispersion. -/
theorem root_transform (p : 0<ν) (v : I → ℂ) (k : SlabGrid n M) :
    gridTransform (complexStiffness (bareRoot ν n M) *ᵥ v) k=(gridFreq ν k:ℂ)*gridTransform v k := by
  have s : (bareRoot ν n M)ᵀ=bareRoot ν n M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_root_positive p).isHermitian.eq
  have t : (complexStiffness (bareRoot ν n M))ᵀ=complexStiffness (bareRoot ν n M) := by
    ext i j; exact congrArg Complex.ofReal (congrFun (congrFun s i) j)
  change slabChar k ⬝ᵥ (complexStiffness (bareRoot ν n M) *ᵥ v)=_*(slabChar k ⬝ᵥ v)
  rw [dotProduct_mulVec,←mulVec_transpose,t,bare_root_character p,smul_dotProduct,smul_eq_mul]
  rfl

/-- The transform of a complex site matrix. -/
def mhat (A : Matrix I I ℂ) (k q : SlabGrid n M) : ℂ := gridTransform2 A k q

theorem mhat_eq (A : Matrix I I ℂ) (k q : SlabGrid n M) :
    mhat A k q=∑ y,∑ x,slabChar q y*(slabChar k x*A x y) := by
  simp only [mhat,gridTransform2,gridTransform,mul_sum]

theorem mhat_tr (A : Matrix I I ℂ) (k q : SlabGrid n M) : mhat Aᵀ k q=mhat A q k := by
  rw [mhat_eq,mhat_eq,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [transpose_apply]; ring

theorem mhat_add (A B : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (A+B) k q=mhat A k q+mhat B k q := by
  simp only [mhat_eq,add_apply,mul_add,sum_add_distrib]

theorem mhat_sub (A B : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (A-B) k q=mhat A k q-mhat B k q := by
  simp only [mhat_eq,sub_apply,mul_sub,sum_sub_distrib]

theorem mhat_smul (c : ℂ) (A : Matrix I I ℂ) (k q : SlabGrid n M) : mhat (c • A) k q=c*mhat A k q := by
  simp only [mhat_eq,smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mhat_energy (A : Matrix I I ℂ) : ∑ k,∑ q,‖mhat A k q‖^2=V^2*∑ x,∑ y,‖A x y‖^2 :=
  grid_transform2_energy A

theorem mhat_root_left (p : 0<ν) (A : Matrix I I ℂ) (k q : SlabGrid n M) :
    mhat (complexStiffness (bareRoot ν n M)*A) k q=(gridFreq ν k:ℂ)*mhat A k q := by
  have e (y : I) : gridTransform (fun x => (complexStiffness (bareRoot ν n M)*A) x y) k=
      (gridFreq ν k:ℂ)*gridTransform (fun x => A x y) k := root_transform p (fun x => A x y) k
  simp only [mhat,gridTransform2,e]
  unfold gridTransform; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem mhat_root_right (p : 0<ν) (A : Matrix I I ℂ) (k q : SlabGrid n M) :
    mhat (A*complexStiffness (bareRoot ν n M)) k q=(gridFreq ν q:ℂ)*mhat A k q := by
  have s : (complexStiffness (bareRoot ν n M))ᵀ=complexStiffness (bareRoot ν n M) := by
    have s : (bareRoot ν n M)ᵀ=bareRoot ν n M := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_root_positive p).isHermitian.eq
    ext i j; exact congrArg Complex.ofReal (congrFun (congrFun s i) j)
  rw [←transpose_transpose (A*_),mhat_tr,transpose_mul,s,mhat_root_left p,mhat_tr]

end transform

/-! ### Blocks -/

/-- `S=(A+D)/2`. -/
def symPart (Y : Matrix J J ℝ) : Matrix I I ℝ := (2:ℝ)⁻¹ • (Y.toBlocks₁₁+Y.toBlocks₂₂)
/-- `R=(B-C)/2`. -/
def rotPart (Y : Matrix J J ℝ) : Matrix I I ℝ := (2:ℝ)⁻¹ • (Y.toBlocks₁₂-Y.toBlocks₂₁)
/-- `P=(A-D)/2`. -/
def difPart (Y : Matrix J J ℝ) : Matrix I I ℝ := (2:ℝ)⁻¹ • (Y.toBlocks₁₁-Y.toBlocks₂₂)
/-- `Q=(B+C)/2`. -/
def mixPart (Y : Matrix J J ℝ) : Matrix I I ℝ := (2:ℝ)⁻¹ • (Y.toBlocks₁₂+Y.toBlocks₂₁)

/-- The opposite-polarization projection. -/
def oppPart (Y : Matrix J J ℝ) : Matrix J J ℝ := fromBlocks (symPart Y) (rotPart Y) (-rotPart Y) (symPart Y)
/-- The equal-polarization projection. -/
def samePart (Y : Matrix J J ℝ) : Matrix J J ℝ := fromBlocks (difPart Y) (mixPart Y) (mixPart Y) (-difPart Y)

theorem opp_add_same (Y : Matrix J J ℝ) : oppPart Y+samePart Y=Y := by
  ext i j
  cases i <;> cases j <;>
    simp [oppPart,samePart,symPart,rotPart,difPart,mixPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem hs_blocks (A B C D : Matrix I I ℝ) :
    hsN (fromBlocks A B C D)^2=hsN A^2+hsN B^2+hsN C^2+hsN D^2 := by
  simp only [hsN_sq,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,sum_add_distrib]
  ring

theorem opp_norm (Y : Matrix J J ℝ) : hsN (oppPart Y)^2=2*(hsN (symPart Y)^2+hsN (rotPart Y)^2) := by
  rw [oppPart,hs_blocks,hsN_neg]; ring

theorem same_norm (Y : Matrix J J ℝ) : hsN (samePart Y)^2=2*(hsN (difPart Y)^2+hsN (mixPart Y)^2) := by
  rw [samePart,hs_blocks,hsN_neg]; ring

theorem polar_pythagoras (Y : Matrix J J ℝ) : hsN Y^2=hsN (oppPart Y)^2+hsN (samePart Y)^2 := by
  rw [opp_norm,same_norm]
  have e : Y=fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ := (fromBlocks_toBlocks Y).symm
  conv_lhs => rw [e,hs_blocks]
  simp only [hsN_sq,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [symPart,rotPart,difPart,mixPart,smul_apply,add_apply,sub_apply,smul_eq_mul]; ring

theorem opp_le (Y : Matrix J J ℝ) : hsN (oppPart Y)≤hsN Y :=
  le_of_sq_le_sq
    (by rw [polar_pythagoras Y]; linarith [sq_nonneg (hsN (samePart Y))]) (hsN_nonneg _)

theorem same_le (Y : Matrix J J ℝ) : hsN (samePart Y)≤hsN Y :=
  le_of_sq_le_sq
    (by rw [polar_pythagoras Y]; linarith [sq_nonneg (hsN (oppPart Y))]) (hsN_nonneg _)

theorem opp_symm {Y : Matrix J J ℝ} (s : Yᵀ=Y) : (symPart Y)ᵀ=symPart Y ∧ (rotPart Y)ᵀ=-rotPart Y := by
  have h (i j : J) : Y j i=Y i j := congrFun (congrFun s i) j
  constructor <;> ext i j <;>
    simp [symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂,h (Sum.inl i) (Sum.inl j),
      h (Sum.inr i) (Sum.inr j),h (Sum.inl i) (Sum.inr j),h (Sum.inr i) (Sum.inl j)] <;> ring

/-- `J₁+J₂` in blocks: a commutator on the opposite part and an
anticommutator on the equal part. -/
theorem spin_blocks {ν : ℝ} (p : 0<ν) (Y : Matrix J J ℝ) :
    symPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)=bareRoot ν n M*rotPart Y-rotPart Y*bareRoot ν n M ∧
    rotPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)=symPart Y*bareRoot ν n M-bareRoot ν n M*symPart Y ∧
    difPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)=-(bareRoot ν n M*mixPart Y+mixPart Y*bareRoot ν n M) ∧
    mixPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)=bareRoot ν n M*difPart Y+difPart Y*bareRoot ν n M := by
  have e : (bareSpin ν)ᵀ*Y+Y*bareSpin ν=
      fromBlocks (-(bareRoot ν n M*Y.toBlocks₂₁)-Y.toBlocks₁₂*bareRoot ν n M)
        (Y.toBlocks₁₁*bareRoot ν n M-bareRoot ν n M*Y.toBlocks₂₂)
        (bareRoot ν n M*Y.toBlocks₁₁-Y.toBlocks₂₂*bareRoot ν n M)
        (bareRoot ν n M*Y.toBlocks₁₂+Y.toBlocks₂₁*bareRoot ν n M) := by
    rw [bare_spin_skew p]
    conv_lhs => rw [(fromBlocks_toBlocks Y).symm]
    rw [bareSpin,fromBlocks_neg,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
    congr 1 <;> simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,neg_neg,neg_zero,
      zero_add,add_zero] <;> abel
  rw [e]
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [symPart,rotPart,difPart,mixPart,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,←smul_sub,←smul_add,←smul_neg] <;>
    congr 1 <;> abel

/-! ### The complex site matrices -/

/-- `S-iR` from two real matrices. -/
def joinC (S R : Matrix I I ℝ) : Matrix I I ℂ := of fun x y => (S x y:ℂ)-Complex.I*R x y

theorem joinC_norm (S R : Matrix I I ℝ) : ∑ x,∑ y,‖joinC S R x y‖^2=hsN S^2+hsN R^2 := by
  simp only [hsN_sq,←sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [←Complex.normSq_eq_norm_sq,joinC,of_apply,Complex.normSq_apply]; simp; ring

/-- The opposite-polarization coefficient `a_{+-}(k,q)` (unnormalized). -/
def pol (Y : Matrix J J ℝ) (k q : SlabGrid n M) : ℂ := mhat (joinC (symPart Y) (rotPart Y)) k q

/-- The equal-polarization coefficient. -/
def eqPol (Y : Matrix J J ℝ) (k q : SlabGrid n M) : ℂ := mhat (joinC (difPart Y) (mixPart Y)) k q

/-- **The norm identity of le:fibre**, before the momentum split. -/
theorem pol_energy (Y : Matrix J J ℝ) : ∑ k,∑ q,‖pol Y k q‖^2=V^2/2*hsN (oppPart Y)^2 := by
  simp only [pol,mhat_energy,joinC_norm,opp_norm]; ring

theorem eq_pol_energy (Y : Matrix J J ℝ) : ∑ k,∑ q,‖eqPol Y k q‖^2=V^2/2*hsN (samePart Y)^2 := by
  simp only [eqPol,mhat_energy,joinC_norm,same_norm]; ring

theorem complex_mul (A B : Matrix I I ℝ) (x y : I) :
    (((A*B) x y:ℝ):ℂ)=(complexStiffness A*complexStiffness B) x y := by
  simp [Matrix.mul_apply,complexStiffness]

theorem join_left (A S R : Matrix I I ℝ) : joinC (A*S) (A*R)=complexStiffness A*joinC S R := by
  ext x y
  simp only [joinC,of_apply,Matrix.mul_apply,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem join_right (A S R : Matrix I I ℝ) : joinC (S*A) (R*A)=joinC S R*complexStiffness A := by
  ext x y
  simp only [joinC,of_apply,Matrix.mul_apply,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `J₁+J₂` acts on the opposite coefficient by `i(Ω(k)-Ω(q))`. -/
theorem pol_spin {ν : ℝ} (p : 0<ν) (Y : Matrix J J ℝ) (k q : SlabGrid n M) :
    pol ((bareSpin ν)ᵀ*Y+Y*bareSpin ν) k q=
      Complex.I*((gridFreq ν k-gridFreq ν q:ℝ):ℂ)*pol Y k q := by
  obtain ⟨a,b,-,-⟩ := spin_blocks p Y
  have e : joinC (symPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)) (rotPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν))=
      Complex.I • (joinC (bareRoot ν n M*symPart Y) (bareRoot ν n M*rotPart Y)-
        joinC (symPart Y*bareRoot ν n M) (rotPart Y*bareRoot ν n M)) := by
    rw [a,b]; ext x y
    simp only [joinC,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_sub]
    linear_combination (((bareRoot ν n M*rotPart Y) x y:ℝ)-((rotPart Y*bareRoot ν n M) x y:ℝ) : ℂ)*
      Complex.I_sq
  rw [pol,e,mhat_smul,mhat_sub,join_left,join_right,mhat_root_left p,mhat_root_right p,pol]
  push_cast; ring

/-- `J₁+J₂` acts on the equal coefficient by `-i(Ω(k)+Ω(q))`. -/
theorem eq_pol_spin {ν : ℝ} (p : 0<ν) (Y : Matrix J J ℝ) (k q : SlabGrid n M) :
    eqPol ((bareSpin ν)ᵀ*Y+Y*bareSpin ν) k q=
      -Complex.I*((gridFreq ν k+gridFreq ν q:ℝ):ℂ)*eqPol Y k q := by
  obtain ⟨-,-,a,b⟩ := spin_blocks p Y
  have e : joinC (difPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)) (mixPart ((bareSpin ν)ᵀ*Y+Y*bareSpin ν))=
      (-Complex.I) • (joinC (bareRoot ν n M*difPart Y) (bareRoot ν n M*mixPart Y)+
        joinC (difPart Y*bareRoot ν n M) (mixPart Y*bareRoot ν n M)) := by
    rw [a,b]; ext x y
    simp only [joinC,of_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_add,Complex.ofReal_neg]
    linear_combination (-(((bareRoot ν n M*mixPart Y) x y:ℝ):ℂ)-(((mixPart Y*bareRoot ν n M) x y:ℝ):ℂ))*
      Complex.I_sq
  rw [eqPol,e,mhat_smul,mhat_add,join_left,join_right,mhat_root_left p,mhat_root_right p,eqPol]
  push_cast; ring

/-- **Equal polarizations are controlled by `(J₁+J₂)Y`.** -/
theorem same_small {ν : ℝ} (p : 0<ν) (Y : Matrix J J ℝ) :
    2*ν*hsN (samePart Y)≤hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν) := by
  set Z := (bareSpin ν)ᵀ*Y+Y*bareSpin ν
  have v : (0:ℝ)<V^2/2 := by have := slab_volume_pos (n:=n) (M:=M); positivity
  have a : (2*ν)^2*(∑ k,∑ q,‖eqPol Y k q‖^2)≤∑ k,∑ q,‖eqPol Z k q‖^2 := by
    simp only [mul_sum]
    refine sum_le_sum fun k _ => sum_le_sum fun q _ => ?_
    rw [eq_pol_spin p,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow (|_|),sq_abs]
    have := gridFreq_ge p k; have := gridFreq_ge p q
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
  rw [eq_pol_energy,eq_pol_energy] at a
  have b : (2*ν*hsN (samePart Y))^2≤hsN (samePart Z)^2 := by
    rw [mul_pow]; refine le_of_mul_le_mul_left ?_ v; linarith
  exact (le_of_sq_le_sq b (hsN_nonneg _)).trans (same_le Z)

/-- **The frequency mismatch of le:fibre**: `V⁻²Σ|(Ω(k)-Ω(q))f|²` is
controlled by `(J₁+J₂)Y`. -/
theorem pol_mismatch {ν : ℝ} (p : 0<ν) (Y : Matrix J J ℝ) :
    ∑ k,∑ q,|gridFreq ν k-gridFreq ν q|^2*‖pol Y k q‖^2≤
      V^2/2*hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2 := by
  have v : (0:ℝ)<V^2/2 := by have := slab_volume_pos (n:=n) (M:=M); positivity
  refine le_trans (le_of_eq ?_) ((pol_energy ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsN_nonneg _) (opp_le _) 2) v.le))
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  rw [pol_spin p,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]

/-- **Reality and symmetry**: for symmetric `Y`, `conj f(k,q)=f(-q,-k)`. In
the form used below: the transform of `conj W` is `f(q,k)`. -/
theorem join_tr {Y : Matrix J J ℝ} (s : Yᵀ=Y) :
    (joinC (symPart Y) (rotPart Y))ᵀ=(joinC (symPart Y) (rotPart Y)).map conj := by
  obtain ⟨a,b⟩ := opp_symm s
  have a' (x y : I) : symPart Y y x=symPart Y x y := congrFun (congrFun a x) y
  have b' (x y : I) : rotPart Y y x=-rotPart Y x y := congrFun (congrFun b x) y
  ext x y
  simp [joinC,a' x y,b' x y]

theorem pol_conj {Y : Matrix J J ℝ} (s : Yᵀ=Y) (k q : SlabGrid n M) :
    mhat ((joinC (symPart Y) (rotPart Y)).map conj) k q=pol Y q k := by
  rw [←join_tr s,mhat_tr]; rfl

end
end SlabHeat3D.EulerSum
