import SlabHeat3D.M4ModeRes
import SlabHeat3D.Slab
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# M4: separating transverse modes (le:dir-face, third line)

directional.tex, proof of le:dir-face: "For the exponential weight separate transverse modes. The
normal diagonal is `a_⊥+3εc̄+v_l` ..."

The self-consistent profile is constant on layers, so the transverse operator
`(L_⊥q)(x)=4q(x)-q(x∓e_1)-q(x∓e_2)` acts layer by layer. Projecting on a real orthonormal
eigenbasis `φ_k` of `L_⊥` (`L_⊥φ_k=μ_kφ_k`) turns each layer equation into the scalar
recursion of [mode_weighted]; Parseval sums the modes back.
-/

namespace SlabHeat3D
open Finset

noncomputable section

variable {M : ℕ} [NeZero M]

/-- The transverse operator on a face. -/
def transOp (q : Face M → ℂ) (x : Face M) : ℂ :=
  4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)-q (x.1,x.2-1)-q (x.1,x.2+1)

/-- The projection of a face vector on a real face vector. -/
def fproj (φ : EuclideanSpace ℝ (Face M)) (q : Face M → ℂ) : ℂ := ∑ x,(φ x:ℂ)*q x

theorem sum_shift1 (f : Face M → ℂ) (c : ZMod M) : ∑ x : Face M,f (x.1+c,x.2)=∑ x,f x :=
  (Equiv.sum_comp ((Equiv.addRight c).prodCongr (Equiv.refl _)) f)

theorem sum_shift2 (f : Face M → ℂ) (c : ZMod M) : ∑ x : Face M,f (x.1,x.2+c)=∑ x,f x :=
  (Equiv.sum_comp ((Equiv.refl _).prodCongr (Equiv.addRight c)) f)

/-- **The transverse operator is diagonal in an eigenbasis.** -/
theorem fproj_transOp {φ : EuclideanSpace ℝ (Face M)} {μ : ℝ}
    (hφ : ∀ x : Face M,4*φ x-φ (x.1-1,x.2)-φ (x.1+1,x.2)-φ (x.1,x.2-1)-φ (x.1,x.2+1)=μ*φ x)
    (q : Face M → ℂ) : fproj φ (transOp q)=μ*fproj φ q := by
  have s1 : ∑ x : Face M,(φ x:ℂ)*q (x.1-1,x.2)=∑ x : Face M,(φ (x.1+1,x.2):ℂ)*q x := by
    rw [← sum_shift1 (fun x => (φ (x.1+1,x.2):ℂ)*q x) (-1)]; simp [sub_eq_add_neg]
  have s2 : ∑ x : Face M,(φ x:ℂ)*q (x.1+1,x.2)=∑ x : Face M,(φ (x.1-1,x.2):ℂ)*q x := by
    rw [← sum_shift1 (fun x => (φ (x.1-1,x.2):ℂ)*q x) 1]; simp
  have s3 : ∑ x : Face M,(φ x:ℂ)*q (x.1,x.2-1)=∑ x : Face M,(φ (x.1,x.2+1):ℂ)*q x := by
    rw [← sum_shift2 (fun x => (φ (x.1,x.2+1):ℂ)*q x) (-1)]; simp [sub_eq_add_neg]
  have s4 : ∑ x : Face M,(φ x:ℂ)*q (x.1,x.2+1)=∑ x : Face M,(φ (x.1,x.2-1):ℂ)*q x := by
    rw [← sum_shift2 (fun x => (φ (x.1,x.2-1):ℂ)*q x) 1]; simp
  simp only [fproj,transOp,mul_sub,sum_sub_distrib,s1,s2,s3,s4,mul_sum]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := congrArg (fun r : ℝ => (r:ℂ)) (hφ x)
  push_cast at h
  linear_combination q x*h

theorem einner_eq (φ q : EuclideanSpace ℝ (Face M)) : inner ℝ φ q=∑ x,φ x*q x := by
  simp only [PiLp.inner_apply]; exact sum_congr rfl fun x _ => mul_comm _ _

/-- **Parseval for complex coefficients on a real orthonormal basis.** -/
theorem fproj_parseval {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Face M)))
    (q : Face M → ℂ) : ∑ k,‖fproj (b k) q‖^2=∑ x,‖q x‖^2 := by
  set qr : EuclideanSpace ℝ (Face M) := WithLp.toLp 2 fun x => (q x).re
  set qi : EuclideanSpace ℝ (Face M) := WithLp.toLp 2 fun x => (q x).im
  have e (k : ι) : fproj (b k) q=(inner ℝ (b k) qr:ℂ)+(inner ℝ (b k) qi:ℂ)*Complex.I := by
    simp only [fproj,qr,qi,einner_eq]
    push_cast
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [← Complex.re_add_im (q x)]
    ring
  have hn (k : ι) : ‖fproj (b k) q‖^2=(inner ℝ (b k) qr)^2+(inner ℝ (b k) qi)^2 := by
    rw [e k,Complex.sq_norm,Complex.normSq_add_mul_I]
  simp only [hn,sum_add_distrib,b.sum_sq_inner_right,EuclideanSpace.norm_sq_eq,qr,qi,Real.norm_eq_abs,sq_abs]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

theorem sum_shift1R (f : Face M → ℝ) (c : ZMod M) : ∑ x : Face M,f (x.1+c,x.2)=∑ x,f x :=
  (Equiv.sum_comp ((Equiv.addRight c).prodCongr (Equiv.refl _)) f)

theorem sum_shift2R (f : Face M → ℝ) (c : ZMod M) : ∑ x : Face M,f (x.1,x.2+c)=∑ x,f x :=
  (Equiv.sum_comp ((Equiv.refl _).prodCongr (Equiv.addRight c)) f)

/-- The real transverse operator as a linear map. -/
def transLin (M : ℕ) [NeZero M] : EuclideanSpace ℝ (Face M) →ₗ[ℝ] EuclideanSpace ℝ (Face M) where
  toFun q := WithLp.toLp 2 fun x => 4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)-q (x.1,x.2-1)-q (x.1,x.2+1)
  map_add' q r := by ext x; simp; ring
  map_smul' a q := by ext x; simp; ring

theorem transLin_symm : (transLin M).IsSymmetric := by
  intro q r
  simp only [einner_eq,transLin,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp]
  have s1 : ∑ x : Face M,q (x.1-1,x.2)*r x=∑ x : Face M,q x*r (x.1+1,x.2) := by
    rw [← sum_shift1R (fun x => q (x.1-1,x.2)*r x) 1]; simp
  have s2 : ∑ x : Face M,q (x.1+1,x.2)*r x=∑ x : Face M,q x*r (x.1-1,x.2) := by
    rw [← sum_shift1R (fun x => q (x.1+1,x.2)*r x) (-1)]; simp [sub_eq_add_neg]
  have s3 : ∑ x : Face M,q (x.1,x.2-1)*r x=∑ x : Face M,q x*r (x.1,x.2+1) := by
    rw [← sum_shift2R (fun x => q (x.1,x.2-1)*r x) 1]; simp
  have s4 : ∑ x : Face M,q (x.1,x.2+1)*r x=∑ x : Face M,q x*r (x.1,x.2-1) := by
    rw [← sum_shift2R (fun x => q (x.1,x.2+1)*r x) (-1)]; simp [sub_eq_add_neg]
  simp only [sub_mul,mul_sub,sum_sub_distrib,s1,s2,s3,s4]
  have : ∑ x : Face M,4*q x*r x=∑ x : Face M,q x*(4*r x) := sum_congr rfl fun _ _ => by ring
  rw [this]; ring

/-- **An orthonormal eigenbasis of the transverse operator.** -/
theorem trans_eigenbasis (M : ℕ) [NeZero M] :
    ∃ (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Face M))) (μ : Fin d → ℝ),
      ∀ k x,4*b k x-b k (x.1-1,x.2)-b k (x.1+1,x.2)-b k (x.1,x.2-1)-b k (x.1,x.2+1)=μ k*b k x := by
  have hT : (transLin M).IsSymmetric := transLin_symm
  refine ⟨_,LinearMap.IsSymmetric.eigenvectorBasis hT rfl,LinearMap.IsSymmetric.eigenvalues hT rfl,fun k x => ?_⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Face M) => v x)
    (LinearMap.IsSymmetric.apply_eigenvectorBasis hT rfl k)
  simp only [transLin,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,
    RCLike.ofReal_real_eq_id,id] at h
  exact h

theorem fproj_add (φ : EuclideanSpace ℝ (Face M)) (f g : Face M → ℂ) :
    fproj φ (fun x => f x+g x)=fproj φ f+fproj φ g := by
  simp only [fproj,mul_add,sum_add_distrib]

theorem fproj_sub (φ : EuclideanSpace ℝ (Face M)) (f g : Face M → ℂ) :
    fproj φ (fun x => f x-g x)=fproj φ f-fproj φ g := by
  simp only [fproj,mul_sub,sum_sub_distrib]

theorem fproj_smul (φ : EuclideanSpace ℝ (Face M)) (α : ℂ) (f : Face M → ℂ) :
    fproj φ (fun x => α*f x)=α*fproj φ f := by
  simp only [fproj,mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- The squared layer norm. -/
def lsq (q : Face M → ℂ) : ℝ := ∑ x,‖q x‖^2

theorem lsq_nonneg (q : Face M → ℂ) : 0 ≤ lsq q := sum_nonneg fun _ _ => sq_nonneg _

/-- **The interior layers, all transverse modes.** For every `κ>0` there are `b∈(0,κ]`, `η₀>0`
and `C` such that: if the layers `P_l` (`0≤l≤n`) satisfy, for `1≤l≤n-1`,
`(ν²+3εV_l+w²)P_l+(2P_l-P_{l+1}-P_{l-1})+L_⊥P_l=T_l` and `|3ε(V_l-c)|≤η₀`, then
`∑e^{-2κ·depth}‖P_l‖²≤C(‖P_0‖²+‖P_1‖²+‖P_{n-1}‖²+‖P_n‖²+∑e^{-2b·depth}‖T_l‖²)`. -/
theorem leg_modes {κ : ℝ} (hκ : 0<κ) :
    ∃ b>0,b ≤ κ ∧ ∃ η₀>0,∃ C ≥ 0,∀ (M : ℕ) [NeZero M] (n : ℕ) (P T : ℕ → Face M → ℂ) (V : ℕ → ℝ)
      (c ν ε : ℝ) (w : ℂ),(∀ l,|3*ε*(V l-c)| ≤ η₀) →
      (∀ l,1 ≤ l → l+1 ≤ n → ∀ x,((ν^2+3*ε*V l:ℝ)+w^2)*P l x+(2*P l x-P (l+1) x-P (l-1) x)+
        transOp (P l) x=T l x) →
      ∑ l ∈ range (n+1),mwt κ n l^2*lsq (P l) ≤
        C*(lsq (P 0)+lsq (P 1)+lsq (P (n-1))+lsq (P n)+∑ l ∈ range (n+1),mwt b n l^2*lsq (T l)) := by
  obtain ⟨b,hb,hbk,η₀,hη₀,C,hC,h⟩ := mode_weighted hκ
  refine ⟨b,hb,hbk,η₀,hη₀,C,hC,?_⟩
  intro M _ n P T V c ν ε w he hint
  obtain ⟨d,B,μ,hB⟩ := trans_eigenbasis M
  have hk : ∀ k,∑ l ∈ range (n+1),mwt κ n l^2*‖fproj (B k) (P l)‖^2 ≤
      C*(‖fproj (B k) (P 0)‖^2+‖fproj (B k) (P 1)‖^2+‖fproj (B k) (P (n-1))‖^2+‖fproj (B k) (P n)‖^2+
        ∑ l ∈ range (n+1),mwt b n l^2*‖fproj (B k) (T l)‖^2) := by
    intro k
    refine h n (((ν^2+3*ε*c+μ k+2:ℝ):ℂ)+w^2) (fun l => fproj (B k) (P l)) (fun l => ((3*ε*(V l-c):ℝ):ℂ))
      (fun l => fproj (B k) (T l)) (fun l => by rw [Complex.norm_real,Real.norm_eq_abs]; exact he l) ?_
    intro l h1 h2
    have e := congrArg (fproj (B k)) (funext (hint l h1 h2))
    rw [fproj_add,fproj_add,fproj_smul,fproj_sub,fproj_sub,fproj_smul,fproj_transOp (hB k)] at e
    simp only at e ⊢
    rw [← e]; push_cast; ring
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => hk k
  rw [sum_comm] at hsum
  simp only [← mul_sum,mul_add,sum_add_distrib] at hsum
  simp only [lsq,← fproj_parseval B,mul_add,mul_sum]
  simp only [mul_sum,sum_add_distrib] at hsum
  rw [sum_comm (s := range (n+1)) (t := univ) (f := fun l k => C*(mwt b n l^2*‖fproj (B k) (T l)‖^2))]
  convert hsum using 2

theorem lsq_shift1 (q : Face M → ℂ) (c : ZMod M) : lsq (fun x => q (x.1+c,x.2))=lsq q :=
  Equiv.sum_comp ((Equiv.addRight c).prodCongr (Equiv.refl _)) (fun x => ‖q x‖^2)

theorem lsq_shift2 (q : Face M → ℂ) (c : ZMod M) : lsq (fun x => q (x.1,x.2+c))=lsq q :=
  Equiv.sum_comp ((Equiv.refl _).prodCongr (Equiv.addRight c)) (fun x => ‖q x‖^2)

theorem five_sq (a1 a2 a3 a4 a5 : ℝ) : (a1+a2+a3+a4+a5)^2 ≤ 5*(a1^2+a2^2+a3^2+a4^2+a5^2) := by
  nlinarith [sq_nonneg (a1-a2),sq_nonneg (a1-a3),sq_nonneg (a1-a4),sq_nonneg (a1-a5),sq_nonneg (a2-a3),
    sq_nonneg (a2-a4),sq_nonneg (a2-a5),sq_nonneg (a3-a4),sq_nonneg (a3-a5),sq_nonneg (a4-a5)]

theorem lsq_transOp (q : Face M → ℂ) : lsq (transOp q) ≤ 100*lsq q := by
  have h1 := lsq_shift1 q (-1); have h2 := lsq_shift1 q 1
  have h3 := lsq_shift2 q (-1); have h4 := lsq_shift2 q 1
  simp only [← sub_eq_add_neg] at h1 h3
  have : lsq (transOp q) ≤ 5*(16*lsq q+lsq (fun x => q (x.1-1,x.2))+lsq (fun x => q (x.1+1,x.2))+
      lsq (fun x => q (x.1,x.2-1))+lsq (fun x => q (x.1,x.2+1))) := by
    simp only [lsq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    simp only [transOp]
    have t := norm_sub_le (4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)-q (x.1,x.2-1)) (q (x.1,x.2+1))
    have t2 := norm_sub_le (4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)) (q (x.1,x.2-1))
    have t3 := norm_sub_le (4*q x-q (x.1-1,x.2)) (q (x.1+1,x.2))
    have t4 := norm_sub_le (4*q x) (q (x.1-1,x.2))
    have t5 : ‖4*q x‖=4*‖q x‖ := by rw [norm_mul]; norm_num
    set A := ‖q x‖; set B1 := ‖q (x.1-1,x.2)‖; set B2 := ‖q (x.1+1,x.2)‖
    set B3 := ‖q (x.1,x.2-1)‖; set B4 := ‖q (x.1,x.2+1)‖
    have hs : ‖4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)-q (x.1,x.2-1)-q (x.1,x.2+1)‖ ≤ 4*A+B1+B2+B3+B4 := by linarith
    have h0 := norm_nonneg (4*q x-q (x.1-1,x.2)-q (x.1+1,x.2)-q (x.1,x.2-1)-q (x.1,x.2+1))
    have h5 := pow_le_pow_left₀ h0 hs 2
    have h6 := five_sq (4*A) B1 B2 B3 B4
    have h7 : (4*A)^2=16*A^2 := by ring
    rw [h7] at h6
    linarith
  rw [h1,h2,h3,h4] at this; linarith

/-- The face row gives the first interior layer: `‖P_1‖²≤3(A²+100)‖P_0‖²+3‖T_0‖²`. -/
theorem face_row_le {P0 P1 T0 : Face M → ℂ} {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A)
    (h : ∀ x,(α-1)*P0 x+(P0 x-P1 x)+transOp P0 x=T0 x) :
    lsq P1 ≤ 3*(A^2+100)*lsq P0+3*lsq T0 := by
  have e : ∀ x,P1 x=α*P0 x+transOp P0 x-T0 x := fun x => by linear_combination -(h x)
  have hA : 0 ≤ A := (norm_nonneg _).trans hα
  have h1 : lsq (fun x => α*P0 x) ≤ A^2*lsq P0 := by
    simp only [lsq,mul_sum]; refine sum_le_sum fun x _ => ?_
    rw [norm_mul,mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hα 2) (sq_nonneg _)
  have h2 := lsq_transOp P0
  have h3 : lsq P1 ≤ 3*(lsq (fun x => α*P0 x)+lsq (transOp P0)+lsq T0) := by
    simp only [lsq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [e x]
    have t := norm_sub_le (α*P0 x+transOp P0 x) (T0 x)
    have t2 := norm_add_le (α*P0 x) (transOp P0 x)
    have := pow_le_pow_left₀ (norm_nonneg _) (t.trans (add_le_add t2 le_rfl)) 2
    nlinarith [sq_nonneg (‖α*P0 x‖-‖transOp P0 x‖),sq_nonneg (‖α*P0 x‖-‖T0 x‖),sq_nonneg (‖transOp P0 x‖-‖T0 x‖)]
  nlinarith [lsq_nonneg P0]

/-- **One leg, the momentum component** (le:dir-face, third line, before the tensor step). For
every `κ>0` there are `b∈(0,κ]`, `η₀>0` and `C` such that, if the layers solve the interior rows
and the two face rows of `(K+w²-wΓ)P=T`, with `|ν²+3εV+w²-w+1|≤A` on the faces and
`|3ε(V_l-c)|≤η₀`, then `∑e^{-2κ·depth}‖P_l‖²≤C(1+A²)(‖P_0‖²+‖P_n‖²+∑e^{-2b·depth}‖T_l‖²)`. -/
theorem leg_p {κ : ℝ} (hκ : 0<κ) :
    ∃ b>0,b ≤ κ ∧ ∃ η₀>0,∃ C ≥ 0,∀ (M : ℕ) [NeZero M] (n : ℕ) (P T : ℕ → Face M → ℂ) (V : ℕ → ℝ)
      (c ν ε A : ℝ) (w : ℂ),2 ≤ n → (∀ l,|3*ε*(V l-c)| ≤ η₀) →
      (∀ l,1 ≤ l → l+1 ≤ n → ∀ x,((ν^2+3*ε*V l:ℝ)+w^2)*P l x+(2*P l x-P (l+1) x-P (l-1) x)+
        transOp (P l) x=T l x) →
      (∀ x,((ν^2+3*ε*V 0:ℝ)+w^2-w)*P 0 x+(P 0 x-P 1 x)+transOp (P 0) x=T 0 x) →
      (∀ x,((ν^2+3*ε*V n:ℝ)+w^2-w)*P n x+(P n x-P (n-1) x)+transOp (P n) x=T n x) →
      ‖((ν^2+3*ε*V 0:ℝ):ℂ)+w^2-w+1‖ ≤ A → ‖((ν^2+3*ε*V n:ℝ):ℂ)+w^2-w+1‖ ≤ A →
      ∑ l ∈ range (n+1),mwt κ n l^2*lsq (P l) ≤
        C*(1+A^2)*(lsq (P 0)+lsq (P n)+∑ l ∈ range (n+1),mwt b n l^2*lsq (T l)) := by
  obtain ⟨b,hb,hbk,η₀,hη₀,C,hC,h⟩ := leg_modes hκ
  refine ⟨b,hb,hbk,η₀,hη₀,C*304,by positivity,?_⟩
  intro M _ n P T V c ν ε A w hn he hint h0 hN hA0 hAN
  have hm := h M n P T V c ν ε w he hint
  have f0 := face_row_le (P0 := P 0) (P1 := P 1) (T0 := T 0) hA0 (fun x => by rw [← h0 x]; ring)
  have fN := face_row_le (P0 := P n) (P1 := P (n-1)) (T0 := T n) hAN (fun x => by rw [← hN x]; ring)
  set S := ∑ l ∈ range (n+1),mwt b n l^2*lsq (T l)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (lsq_nonneg _)
  have hT0 : lsq (T 0) ≤ S := by
    have := single_le_sum (f := fun l => mwt b n l^2*lsq (T l)) (fun _ _ => mul_nonneg (sq_nonneg _) (lsq_nonneg _))
      (mem_range.mpr (by omega : 0<n+1))
    have e : mwt b n 0=1 := by simp [mwt,mdepth]
    simpa [e] using this
  have hTn : lsq (T n) ≤ S := by
    have := single_le_sum (f := fun l => mwt b n l^2*lsq (T l)) (fun _ _ => mul_nonneg (sq_nonneg _) (lsq_nonneg _))
      (mem_range.mpr (by omega : n<n+1))
    have e : mwt b n n=1 := by simp [mwt,mdepth]
    simpa [e] using this
  have hp0 := lsq_nonneg (P 0); have hpn := lsq_nonneg (P n)
  have hA2 : 0 ≤ A^2 := sq_nonneg A
  calc _ ≤ _ := hm
    _ ≤ C*((1+3*(A^2+100))*(lsq (P 0)+lsq (P n))+7*S) := by
        refine mul_le_mul_of_nonneg_left ?_ hC; nlinarith
    _ ≤ _ := by
        refine le_of_sub_nonneg ?_
        have : 0 ≤ C*((304*(1+A^2)-(1+3*(A^2+100)))*(lsq (P 0)+lsq (P n))+(304*(1+A^2)-7)*S) := by
          refine mul_nonneg hC (add_nonneg (mul_nonneg (by nlinarith) (by positivity)) (mul_nonneg (by nlinarith) hS0))
        nlinarith

end
end SlabHeat3D
