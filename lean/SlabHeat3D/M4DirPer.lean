import SlabHeat3D.M4DirReal

/-!
# M4: the interior principal symbol of the realization

directional.tex, "Realization of a directional weight": "its interior principal symbol is `a`". On
the periodic lattice with constant coefficients, the kernels are translation kernels `f(x-y)`
(`perK`), the characters are their eigenvectors with eigenvalue `f̂(k)=∑_df(d)χ_k(-d)`, and the
realization matrix `[[UEU,UÕ],[-ÕU,Ẽ]]` with `U` the bare periodic root is exactly
polarization-diagonal: `A e_{k,s}=(Ω²Ê-isΩÔ)e_{k,s}` (`perReal_eig`). For a real even profile `Ê`
is real and for a real odd profile `-iÔ` is real, so this is `Ω²E+sΩO` of eq:dir-symbol.
-/

namespace SlabHeat3D
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A real matrix acting on a complex vector. -/
def cAct {X : Type*} [Fintype X] (A : Matrix X X ℝ) (w : X → ℂ) (x : X) : ℂ := ∑ y,(A x y:ℂ)*w y

theorem cAct_mul {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (w : X → ℂ) :
    cAct (A*B) w=cAct A (cAct B w) := by
  funext x
  simp only [cAct,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by ring

theorem cAct_add {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (w : X → ℂ) :
    cAct (A+B) w=cAct A w+cAct B w := by
  funext x; simp only [cAct,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,Pi.add_apply]

theorem cAct_smul {X : Type*} [Fintype X] (r : ℝ) (A : Matrix X X ℝ) (w : X → ℂ) :
    cAct (r • A) w=(r:ℂ) • cAct A w := by
  funext x; simp only [cAct,smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,← mul_sum,Pi.smul_apply]

theorem cAct_neg {X : Type*} [Fintype X] (A : Matrix X X ℝ) (w : X → ℂ) : cAct (-A) w=-cAct A w := by
  funext x; simp only [cAct,neg_apply,Complex.ofReal_neg,neg_mul,sum_neg_distrib,Pi.neg_apply]

theorem cAct_eig {X : Type*} [Fintype X] {A : Matrix X X ℝ} {w : X → ℂ} {a : ℂ}
    (h : ∀ x,cAct A w x=a*w x) : cAct A w=a • w := funext fun x => by rw [h]; rfl

theorem cAct_smulv {X : Type*} [Fintype X] (A : Matrix X X ℝ) (c : ℂ) (w : X → ℂ) :
    cAct A (c • w)=c • cAct A w := by
  funext x; simp only [cAct,Pi.smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- The periodic translation kernel `f(x-y)`. -/
def perK (f : I → ℝ) : Matrix I I ℝ := fun x y => f (x-y)

/-- Its eigenvalue on `χ_k`. -/
def perHat (f : I → ℝ) (k : SlabGrid n M) : ℂ := ∑ d,(f d:ℂ)*slabChar k (-d)

theorem perK_char (f : I → ℝ) (k : SlabGrid n M) : cAct (perK f) (slabChar k)=perHat f k • slabChar k := by
  funext x
  simp only [cAct,perK,perHat,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [← (Equiv.subLeft x).sum_comp (fun d => (f d:ℂ)*slabChar k (-d)*slabChar k x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.subLeft_apply]
  rw [mul_assoc,← slab_char_add,show -(x-y)+x=y by abel]

theorem root_char' {ν : ℝ} (hν : 0<ν) (k : SlabGrid n M) :
    cAct (bareRoot ν n M) (slabChar k)=(bareFrequency ν (gridPoint 0 k):ℂ) • slabChar k :=
  funext fun x => root_char hν k x

theorem cAct_fromBlocks (A B C D : Matrix I I ℝ) (u w : I → ℂ) :
    cAct (fromBlocks A B C D) (Sum.elim u w)=Sum.elim (cAct A u+cAct B w) (cAct C u+cAct D w) := by
  funext x
  rcases x with x|x <;> simp [cAct,Fintype.sum_sum_type]

theorem waveSign_sq (s : Bool) : (waveSign s:ℂ)^2=1 := by cases s <;> simp [waveSign]

/-- **The periodic realization is polarization-diagonal with eigenvalue `Ω²Ê-isΩÔ`.** -/
theorem perReal_eig {ν : ℝ} (hν : 0<ν) (fE fO : I → ℝ) (β : SlabGrid n M × Bool) :
    cAct (realMat (bareRoot ν n M) (perK fE) (perK fO)) (pe β)=
      ((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat fE β.1-
        Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat fO β.1) • pe β := by
  have hU := root_char' (n:=n) (M:=M) hν β.1
  have hE := perK_char fE β.1
  have hO := perK_char fO β.1
  have pe_eq : pe β=Sum.elim ((vc n M*energyPolar β.2 false) • slabChar β.1) ((vc n M*energyPolar β.2 true) • slabChar β.1) := by
    funext x; rcases x with x|x <;> simp [pe] <;> ring
  rw [pe_eq,realMat,cAct_fromBlocks]
  simp only [cAct_mul,cAct_add,cAct_smul,cAct_neg,cAct_smulv,hU,hE,hO,smul_smul]
  have r := polar_rel2 β.2
  have w2 := waveSign_sq β.2
  set Ω : ℂ := (bareFrequency ν (gridPoint 0 β.1):ℂ)
  set χ := slabChar (n:=n) (M:=M) β.1
  funext x
  rcases x with x|x <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,
    smul_eq_mul] <;> push_cast
  · linear_combination (Ω*perHat fO β.1*vc n M*χ x*(Complex.I*waveSign β.2))*r+
      (Ω*perHat fO β.1*vc n M*χ x*energyPolar β.2 true*Complex.I^2)*w2+
      (Ω*perHat fO β.1*vc n M*χ x*energyPolar β.2 true)*Complex.I_sq
  · linear_combination (-(Ω*perHat fO β.1*vc n M*χ x))*r

/-- **The symbol of a shifted profile**: `f(·-e)` has symbol `f̂·χ_k(-e)`. -/
theorem perHat_shift (f : I → ℝ) (e : I) (k : SlabGrid n M) :
    perHat (fun d => f (d-e)) k=perHat f k*slabChar k (-e) := by
  simp only [perHat,sum_mul]
  rw [← (Equiv.subRight e).sum_comp (fun d => (f d:ℂ)*slabChar k (-d)*slabChar k (-e))]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_assoc,← slab_char_add]
  simp only [Equiv.subRight_apply]
  congr 2; abel

/-- **The central-difference profile** `f(·-e)-f(·+e)` has symbol `f̂(χ_k(-e)-χ_k(e))`. -/
theorem perHat_central (f : I → ℝ) (e : I) (k : SlabGrid n M) :
    perHat (fun d => f (d-e)-f (d+e)) k=perHat f k*(slabChar k (-e)-slabChar k e) := by
  have h1 := perHat_shift f e k
  have h2 := perHat_shift f (-e) k
  simp only [sub_neg_eq_add,neg_neg] at h2
  have : perHat (fun d => f (d-e)-f (d+e)) k=perHat (fun d => f (d-e)) k-perHat (fun d => f (d+e)) k := by
    simp only [perHat,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [this,h1,h2]; ring

end
end SlabHeat3D
