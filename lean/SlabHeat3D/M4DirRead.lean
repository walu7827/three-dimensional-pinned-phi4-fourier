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

/-- The normal difference profile `f(δ-1)-f(δ+1)` of the first-order term. -/
def ndiff (f : ℤ → Face M → ℝ) : ℤ → Face M → ℝ := fun d y => f (d-1) y-f (d+1) y

/-- Both layers interior. -/
def bothInt (l l' : I) : Prop := 0<l.1.val ∧ l.1.val<n ∧ 0<l'.1.val ∧ l'.1.val<n

instance (l l' : I) : Decidable (bothInt l l') := by unfold bothInt; infer_instance

/-- **First-order expansion in `1/n`, as a quadratic form** (le:dir-transport, "expand the
midpoint coefficients to first order in `1/n`; the second-order remainder times `n` is
negligible"): on interior pairs, `n([K_H,E_c]-\text{tail})` is the midpoint kernel
`E_{gc'}(ndiff f)` up to `gB/(2n)·F_1`. -/
theorem first_form (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) {c c1 c2 : ℝ → ℝ} {B : ℝ}
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c (c1 x) x) (hc1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c1 (c2 x) x)
    (hB : ∀ x ∈ Set.Icc (0:ℝ) 1,|c2 x| ≤ B) (f : ℤ → Face M → ℝ) {F1 : ℝ}
    (hF : ∀ l : I,∑ l' : I,(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1)
    (hF' : ∀ l' : I,∑ l : I,(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2))) ≤ F1) (x z : I → ℝ) :
    |∑ l,∑ l',x l*(if bothInt l l' then (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' else 0)*z l'| ≤
      g*B/(2*n)*F1*((1/2)*∑ l,x l^2+(1/2)*∑ l,z l^2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  set k := g*B/(2*n)
  have hk : 0 ≤ k := by positivity
  set A : I → I → ℝ := fun l l' => k*(abs (ndiff f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)))
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => by positivity
  have pt : ∀ l l',|(if bothInt l l' then (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' else 0)| ≤ A l l' := by
    intro l l'
    split_ifs with h
    · obtain ⟨h0,h1,h0',h1'⟩ := h
      have := mid_comm_first ν g ε hg v hc hc1 hB f l l' h0 h1 h0' h1'
      have e : midK n (fun y => g*c1 y) (ndiff f) l l'=g*c1 ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*
          (f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2)) := by
        simp only [midK,ndiff]
      rw [e]; simpa only [A,ndiff] using this
    · rw [abs_zero]; exact hA0 l l'
  have row : ∀ l,∑ l',A l l' ≤ k*F1 := fun l => by
    simp only [A,← mul_sum]; exact mul_le_mul_of_nonneg_left (hF l) hk
  have col : ∀ l',∑ l,A l l' ≤ k*F1 := fun l' => by
    simp only [A,← mul_sum]; exact mul_le_mul_of_nonneg_left (hF' l') hk
  calc _ ≤ ∑ l,∑ l',A l l'*(abs (x l))*(abs (z l')) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun l' _ => ?_))
        rw [abs_mul,abs_mul]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pt l l') (abs_nonneg (x l))) (abs_nonneg (z l'))
        linarith
    _ ≤ (1/2)*∑ l,k*F1*x l^2+(1/2)*∑ l,k*F1*z l^2 := wschur_le A hA0 _ _ row col x z
    _=_ := by simp only [← mul_sum]; ring

theorem ndiff_range {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) : NRange (R+1) (ndiff f) := by
  intro d y hd
  simp only [ndiff]
  rw [hf _ _ (by rw [lt_abs] at hd ⊢; push_cast at hd; omega),hf _ _ (by rw [lt_abs] at hd ⊢; push_cast at hd; omega),
    sub_zero]

/-- **The rest is confined to the fixed face band** (le:dir-transport, "terms confined to a fixed
face band, coming from the cut bonds, the free ends…"): off interior pairs, the first-order
remainder vanishes unless both layers have depth at most `R+1`. -/
theorem first_face (ν g ε : ℝ) (v : Field n M) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f)
    (c c1 : ℝ → ℝ) (l l' : I) (hi : ¬ bothInt l l')
    (hne : (n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-midK n (fun y => g*c1 y) (ndiff f) l l' ≠ 0) :
    depthR l ≤ (R+1:ℕ) ∧ depthR l' ≤ (R+1:ℕ) := by
  have near : l.1.val ≤ l'.1.val+(R+1) ∧ l'.1.val ≤ l.1.val+(R+1) := by
    by_contra hc
    have hc' : R+2 ≤ l.1.val-l'.1.val ∨ R+2 ≤ l'.1.val-l.1.val := by omega
    apply hne
    rw [mid_comm_range ν g ε v hf c l l' hc',midK_range hf c l l' (by omega),
      midK_range (ndiff_range hf) _ l l' (by omega)]
    ring
  have hl := l.1.isLt; have hl' := l'.1.isLt
  unfold bothInt at hi
  unfold depthR
  constructor <;> (norm_cast; omega)

end
end SlabHeat3D
