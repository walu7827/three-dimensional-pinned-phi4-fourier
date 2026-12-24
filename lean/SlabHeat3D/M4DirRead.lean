import SlabHeat3D.M4DirDiag

/-!
# M4: the readout `[v_s∂_xa_s]` of the first-order term

directional.tex, the realization and le:dir-transport: the polarization-diagonal half of the
first-order term is the symmetric product of the position factor with the periodically sampled
wave-number factor, `[v_s∂_xa_s]`, up to `O(1/n)` and face terms. This file collects the
bilinear-form bookkeeping on `y=(m,p)` and the exact algebra; the estimates are `sym_mid_form`,
`posComm_form` and `first_polMat`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The bilinear form of a matrix. -/
def bil {X : Type*} [Fintype X] (A : Matrix X X ℝ) (y z : X → ℝ) : ℝ := ∑ a,∑ b,y a*A a b*z b

theorem bil_add {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (y z : X → ℝ) : bil (A+B) y z=bil A y z+bil B y z := by
  simp only [bil,add_apply,← sum_add_distrib]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_sub {X : Type*} [Fintype X] (A B : Matrix X X ℝ) (y z : X → ℝ) : bil (A-B) y z=bil A y z-bil B y z := by
  simp only [bil,sub_apply,← sum_sub_distrib]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_smul {X : Type*} [Fintype X] (r : ℝ) (A : Matrix X X ℝ) (y z : X → ℝ) : bil (r • A) y z=r*bil A y z := by
  simp only [bil,smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_fromBlocks (A B C D : Matrix I I ℝ) (y z : J → ℝ) :
    bil (fromBlocks A B C D) y z=bil A (y ∘ Sum.inl) (z ∘ Sum.inl)+bil B (y ∘ Sum.inl) (z ∘ Sum.inr)+
      bil C (y ∘ Sum.inr) (z ∘ Sum.inl)+bil D (y ∘ Sum.inr) (z ∘ Sum.inr) := by
  simp only [bil,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Function.comp,sum_add_distrib]
  ring

/-- The position multiplier on both components. -/
def posJ (c : ℝ → ℝ) : Matrix J J ℝ := fromBlocks (posMul c) 0 0 (posMul c)

theorem rotS_posJ (c : ℝ → ℝ) : (rotS : Matrix J J ℝ)*posJ c=posJ c*rotS := by
  rw [rotS,posJ,fromBlocks_multiply,fromBlocks_multiply]; simp

/-- **The polarization-diagonal half commutes with the symmetric product by a position factor**:
`½(G-SGS)=½(ΦP_d+P_dΦ)` for `G=½(ΦP+PΦ)`, `P_d=½(P-SPS)`, since `S` commutes with `Φ`. -/
theorem diag_half_sym (c : ℝ → ℝ) (P : Matrix J J ℝ) :
    (1/2:ℝ) • ((1/2:ℝ) • (posJ c*P+P*posJ c)-rotS*((1/2:ℝ) • (posJ c*P+P*posJ c))*rotS)=
      (1/2:ℝ) • (posJ c*((1/2:ℝ) • (P-rotS*P*rotS))+((1/2:ℝ) • (P-rotS*P*rotS))*posJ c) := by
  have h := rotS_posJ (n:=n) (M:=M) c
  have e1 : (rotS : Matrix J J ℝ)*(posJ c*P)*rotS=posJ c*(rotS*P*rotS) := by
    rw [← Matrix.mul_assoc,h]; simp only [Matrix.mul_assoc]
  have e2 : (rotS : Matrix J J ℝ)*(P*posJ c)*rotS=(rotS*P*rotS)*posJ c := by
    simp only [Matrix.mul_assoc,← h]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.mul_sub,Matrix.sub_mul,smul_sub,smul_add,e1,e2]
  module

end
end SlabHeat3D
