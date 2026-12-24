import SlabHeat3D.M4P1Pou
import SlabHeat3D.M4DirSymStep

/-!
# M4, (P1): auxiliary facts for the frozen-symbol argument

The quantized symbol `[a]=∑_i\frac12(g_i(x)σ_i+σ_ig_i(x))` on one leg (`quantSym`), its entries, the
diagonal position factor, the count of a periodic shift, and the seam: a short periodic step in the
normal direction either stays short or joins two points near the faces.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Fin.CommRing

/-- **A short periodic step either stays short or crosses the seam near both faces.** -/
theorem fin_step_cases {n R : ℕ} (hR : 2*R<n+1) (a b : Fin (n+1)) (k : ℤ) (hk : |k| ≤ R)
    (hb : b=a-(k:Fin (n+1))) :
    |(b.val:ℤ)-a.val| ≤ R ∨ (min a.val (n-a.val)<R ∧ min b.val (n-b.val)<R) := by
  have hz : (((b.val:ℤ)+k-a.val : ℤ) : Fin (n+1))=0 := by
    rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Fin.cast_val_eq_self,Fin.cast_val_eq_self,hb]
    ring
  rw [CharP.intCast_eq_zero_iff (Fin (n+1)) (n+1)] at hz
  obtain ⟨q,hq⟩ := hz
  have ha := a.isLt; have hb' := b.isLt
  have hk1 := abs_le.mp hk
  have q_le : q ≤ 1 := by
    by_contra hc; push Not at hc
    have : ((n:ℤ)+1)*2 ≤ ((n+1:ℕ):ℤ)*q := by push_cast; nlinarith
    omega
  have q_ge : -1 ≤ q := by
    by_contra hc; push Not at hc
    have : ((n+1:ℕ):ℤ)*q ≤ ((n:ℤ)+1)*(-2) := by push_cast; nlinarith
    omega
  have : q=-1 ∨ q=0 ∨ q=1 := by omega
  rcases this with h|h|h
  · right; subst h; push_cast at hq; constructor <;> omega
  · left; subst h; rw [abs_le]; push_cast at hq; constructor <;> omega
  · right; subst h; push_cast at hq; constructor <;> omega


theorem bil_diag_left {X : Type*} [Fintype X] [DecidableEq X] (d : X → ℝ) (P : Matrix X X ℝ) (y z : X → ℝ) :
    bil (diagonal d*P) y z=bil P (fun x => d x*y x) z := by
  unfold bil; simp only [diagonal_mul]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_diag_right {X : Type*} [Fintype X] [DecidableEq X] (d : X → ℝ) (P : Matrix X X ℝ) (y z : X → ℝ) :
    bil (P*diagonal d) y z=bil P y (fun x => d x*z x) := by
  unfold bil; simp only [mul_diagonal]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_lin_left {X : Type*} [Fintype X] (P : Matrix X X ℝ) (a : ℝ) (v d w : X → ℝ) :
    bil P (fun x => a*v x+d x) w=a*bil P v w+bil P d w := by
  unfold bil; rw [mul_sum,← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring

theorem bil_lin_right {X : Type*} [Fintype X] (P : Matrix X X ℝ) (a : ℝ) (v d w : X → ℝ) :
    bil P w (fun x => a*v x+d x)=a*bil P w v+bil P w d := by
  unfold bil; rw [mul_sum,← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The normal layer of a slab coordinate. -/
def lay (z : J) : ℕ := (jSite z).1.val

theorem lay_le (z : J) : lay z ≤ n := Nat.lt_succ_iff.mp (jSite z).1.isLt

theorem posJ_diag (c : ℝ → ℝ) : posJ (n:=n) (M:=M) c=diagonal fun z => c ((lay z:ℝ)/n) := by
  unfold posJ posMul
  rw [fromBlocks_diagonal]; congr 1; funext z; rcases z with z|z <;> rfl

/-- **The quantized symbol** `[a]=∑_i\frac12(g_i(x)σ_i+σ_ig_i(x))`, `σ_i` trigonometric. -/
def quantSym {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (c : ι → κ → Bool → ℂ) (h : ι → κ → ℤ × ℤ × ℤ) :
    Matrix J J ℝ :=
  ∑ i,(1/2:ℝ) • (posJ (g i)*polMat (trigSym (c i) (h i))+polMat (trigSym (c i) (h i))*posJ (g i))

theorem quantSym_bil {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (c : ι → κ → Bool → ℂ)
    (h : ι → κ → ℤ × ℤ × ℤ) (y : J → ℝ) :
    bil (quantSym (n:=n) (M:=M) g c h) y y=∑ i,(1/2)*(bil (polMat (trigSym (c i) (h i))) (fun x => g i ((lay x:ℝ)/n)*y x) y+
      bil (polMat (trigSym (c i) (h i))) y (fun x => g i ((lay x:ℝ)/n)*y x)) := by
  unfold quantSym
  rw [bil_fsum]; refine sum_congr rfl fun i _ => ?_
  rw [bil_smul,bil_add,posJ_diag,bil_diag_left,bil_diag_right]

theorem quantSym_entry {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (c : ι → κ → Bool → ℂ)
    (h : ι → κ → ℤ × ℤ × ℤ) (x z : J) :
    quantSym (n:=n) (M:=M) g c h x z=∑ i,(1/2)*(g i ((lay x:ℝ)/n)+g i ((lay z:ℝ)/n))*polMat (trigSym (c i) (h i)) x z := by
  unfold quantSym
  rw [Matrix.sum_apply]; refine sum_congr rfl fun i _ => ?_
  simp only [posJ_diag,smul_apply,add_apply,diagonal_mul,mul_diagonal,smul_eq_mul]; ring

theorem count_site (s : I) : ∑ z : J,(if jSite z=s then (1:ℝ) else 0)=2 := by
  rw [Fintype.sum_sum_type]
  simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
  simp only [sum_ite_eq',mem_univ,if_true]; norm_num

/-- **Pairs at a fixed periodic shift**: `∑_{x,z:\,s(z)=s(x)-g}|f_x||f_z|≤2∑f^2`. -/
theorem shift_pair_sum (f : J → ℝ) (g : I) :
    ∑ x,∑ z,(if jSite z=jSite x-g then (abs (f x))*(abs (f z)) else 0) ≤ 2*∑ x,f x^2 := by
  have p : ∀ x z,(if jSite z=jSite x-g then (abs (f x))*(abs (f z)) else 0) ≤
      (1/2)*((if jSite z=jSite x-g then (1:ℝ) else 0)*f x^2)+(1/2)*((if jSite x=jSite z+g then (1:ℝ) else 0)*f z^2) := by
    intro x z
    have e : (jSite z=jSite x-g) ↔ (jSite x=jSite z+g) := by
      constructor <;> intro hh
      · rw [hh]; abel
      · rw [hh]; abel
    by_cases hc : jSite z=jSite x-g
    · simp only [if_pos hc,if_pos (e.mp hc),one_mul]
      nlinarith [sq_nonneg ((abs (f x))-(abs (f z))),sq_abs (f x),sq_abs (f z)]
    · simp only [if_neg hc,if_neg (fun hh => hc (e.mpr hh)),zero_mul,mul_zero,add_zero,le_refl]
  calc _ ≤ ∑ x,∑ z,((1/2)*((if jSite z=jSite x-g then (1:ℝ) else 0)*f x^2)+
        (1/2)*((if jSite x=jSite z+g then (1:ℝ) else 0)*f z^2)) := sum_le_sum fun x _ => sum_le_sum fun z _ => p x z
    _=(1/2)*∑ x,(∑ z,(if jSite z=jSite x-g then (1:ℝ) else 0))*f x^2+
        (1/2)*∑ z,(∑ x,(if jSite x=jSite z+g then (1:ℝ) else 0))*f z^2 := by
        rw [sum_congr rfl fun x _ => sum_add_distrib,sum_add_distrib]
        congr 1
        · rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sum_mul,mul_sum]
        · rw [sum_comm,mul_sum]; exact sum_congr rfl fun z _ => by rw [sum_mul,mul_sum]
    _=2*∑ x,f x^2 := by simp only [count_site]; rw [← mul_sum]; ring

theorem trigSym_norm {κ : Type} [Fintype κ] (c : κ → Bool → ℂ) (h : κ → ℤ × ℤ × ℤ) (β : SlabGrid n M × Bool) :
    ‖trigSym c h β‖ ≤ ∑ j,∑ s,‖c j s‖ := by
  unfold trigSym
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hp : ‖pw (h j) (gwv β.1)‖=1 := by simp [pw]
  rw [hp,mul_one]
  exact single_le_sum (f:=fun s => ‖c j s‖) (fun s _ => norm_nonneg _) (mem_univ β.2)

theorem polMat_bil_lin {ι : Type} [Fintype ι] (a : ι → ℝ) (σ : ι → SlabGrid n M × Bool → ℂ) (u : J → ℝ) :
    bil (polMat (fun β => ∑ i,(a i:ℂ)*σ i β)) u u=∑ i,a i*bil (polMat (σ i)) u u := by
  simp only [polMat_bil,sum_mul,Complex.re_sum]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun β _ => ?_
  rw [show (a i:ℂ)*σ i β*conj (coef pe (cxv u) β)*coef pe (cxv u) β=
    (a i:ℂ)*(σ i β*conj (coef pe (cxv u) β)*coef pe (cxv u) β) by ring,Complex.re_ofReal_mul]

end
end SlabHeat3D
