import SlabHeat3D.M4P1Kernel
import SlabHeat3D.M4DirRead

/-!
# M4, (P1): forms of a polarization-diagonal multiplier

`⟨u,(\mathrm{polMat}\,σ)v⟩=\Re\sum_βσ_β\overline{\hat u_β}\hat v_β` on real vectors, with Parseval:
`|⟨u,σv⟩|^2≤(\sup|σ|)^2‖u‖^2‖v‖^2`, and `⟨u,σu⟩≥0` when `\Re σ≥0` ("use the Fourier transform for
the frozen diagonal symbol").
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The complexification of a real vector. -/
def cxv (u : J → ℝ) : J → ℂ := fun x => (u x:ℂ)

theorem polMat_bil (σ : SlabGrid n M × Bool → ℂ) (u v : J → ℝ) :
    bil (polMat σ) u v=(∑ β,σ β*conj (coef pe (cxv u) β)*coef pe (cxv v) β).re := by
  have key : ∑ β,σ β*conj (coef pe (cxv u) β)*coef pe (cxv v) β=
      ∑ x,∑ y,((u x*v y:ℝ):ℂ)*∑ β,σ β*pe β x*conj (pe β y) := by
    have e1 : ∀ β,σ β*conj (coef pe (cxv u) β)*coef pe (cxv v) β=
        ∑ x,∑ y,σ β*(pe β x*(u x:ℂ))*(conj (pe β y)*(v y:ℂ)) := by
      intro β
      simp only [coef,cxv,map_sum,map_mul,Complex.conj_conj,Complex.conj_ofReal]
      rw [mul_assoc,Finset.sum_mul_sum,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp only [e1]
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun β _ => ?_
    push_cast; ring
  rw [key,Complex.re_sum]
  unfold bil polMat polMatC
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]; refine sum_congr rfl fun y _ => ?_
  rw [Complex.re_ofReal_mul]; ring

theorem coef_parseval (u : J → ℝ) : ∑ β,‖coef pe (cxv (n:=n) (M:=M) u) β‖^2=∑ x,u x^2 := by
  have h := parseval pe_orth pe_compl (cxv (n:=n) (M:=M) u)
  simp only [Complex.normSq_eq_norm_sq] at h
  rw [← h]; refine sum_congr rfl fun x _ => ?_
  simp [cxv,Complex.norm_real]

/-- **The bilinear bound** `|⟨u,σv⟩|^2≤S^2‖u‖^2‖v‖^2`. -/
theorem polMat_bil_sq {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (u v : J → ℝ) :
    (bil (polMat σ) u v)^2 ≤ S^2*(∑ x,u x^2)*(∑ x,v x^2) := by
  rw [polMat_bil]
  set a := fun β => ‖coef pe (cxv (n:=n) (M:=M) u) β‖
  set b := fun β => ‖coef pe (cxv (n:=n) (M:=M) v) β‖
  have h1 : |(∑ β,σ β*conj (coef pe (cxv u) β)*coef pe (cxv v) β).re| ≤ S*∑ β,a β*b β := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [mul_sum]; refine sum_le_sum fun β _ => ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have := mul_nonneg (norm_nonneg (coef pe (cxv (n:=n) (M:=M) u) β)) (norm_nonneg (coef pe (cxv (n:=n) (M:=M) v) β))
    calc ‖σ β‖*‖coef pe (cxv u) β‖*‖coef pe (cxv v) β‖=‖σ β‖*(a β*b β) := by simp only [a,b]; ring
      _ ≤ S*(a β*b β) := mul_le_mul_of_nonneg_right (hS β) this
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  have ea : ∑ β,a β^2=∑ x,u x^2 := by rw [← coef_parseval]
  have eb : ∑ β,b β^2=∑ x,v x^2 := by rw [← coef_parseval]
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (Classical.arbitrary _))
  have hab : 0 ≤ ∑ β,a β*b β := sum_nonneg fun β _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have k1 : ((∑ β,σ β*conj (coef pe (cxv u) β)*coef pe (cxv v) β).re)^2 ≤ (S*∑ β,a β*b β)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have k2 : (∑ β,a β*b β)^2 ≤ (∑ x,u x^2)*(∑ x,v x^2) := by rw [← ea,← eb]; exact cs
  calc _ ≤ (S*∑ β,a β*b β)^2 := k1
    _=S^2*(∑ β,a β*b β)^2 := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k2 (sq_nonneg S)

/-- **Positivity of a nonnegative frozen symbol.** -/
theorem polMat_bil_nonneg {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,0 ≤ (σ β).re) (u : J → ℝ) :
    0 ≤ bil (polMat σ) u u := by
  rw [polMat_bil,Complex.re_sum]
  refine sum_nonneg fun β _ => ?_
  rw [mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.re_mul_ofReal]
  exact mul_nonneg (hσ β) (Complex.normSq_nonneg _)

end
end SlabHeat3D
