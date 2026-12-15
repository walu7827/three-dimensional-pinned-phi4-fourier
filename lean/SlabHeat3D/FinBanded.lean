import SlabHeat3D.DivKernel

/-! # M3, Lemma st-spec: banded matrices on a path

Paper (proof of Lemma st-spec): "`G_x(P)^{-1}-I` and its first
`θ`-derivative are `O(ε)` and exponentially banded"; "Products of an
end-bounded matrix with exponentially banded matrices are end-bounded, by
geometric sums."

On `Fin N` with distance `|i-j|`: products of banded matrices are banded
at half the rate; `1+εA` is invertible for small `ε` and its inverse minus
the identity is `O(ε)` and banded (weighted row sums with weight
`e^{t|i-j|/2}`, the inverse identity `R=-εA-εAR` and the maximal row);
a banded matrix times an end-bounded one is end-bounded.
-/

namespace SlabHeat3D
open Finset Real Matrix
noncomputable section

variable {N : ℕ}

/-- `|i-j|` on `Fin N`. -/
def fd (i j : Fin N) : ℝ := |((i:ℕ):ℝ)-((j:ℕ):ℝ)|

theorem fd_nonneg (i j : Fin N) : 0 ≤ fd i j := abs_nonneg _
theorem fd_self (i : Fin N) : fd i i=0 := by simp [fd]
theorem fd_comm (i j : Fin N) : fd i j=fd j i := abs_sub_comm _ _
theorem fd_tri (i j k : Fin N) : fd i k ≤ fd i j+fd j k := abs_sub_le _ _ _

/-- Exponentially banded on the path. -/
def FBanded (A : Matrix (Fin N) (Fin N) ℝ) (C t : ℝ) : Prop := ∀ i j,|A i j| ≤ C*Real.exp (-t*fd i j)

theorem geom_fin_le {t : ℝ} (ht : 0<t) (i : Fin N) : (∑ j : Fin N,Real.exp (-t*fd i j)) ≤ geomZ t := by
  have inj : Set.InjOn (fun j : Fin N => ((j:ℕ):ℤ)-((i:ℕ):ℤ)) (univ : Finset (Fin N)) := by
    intro a _ b _ h; simp only at h; exact Fin.ext (by omega)
  have e : (∑ j : Fin N,Real.exp (-t*fd i j))=∑ m ∈ univ.image (fun j : Fin N => ((j:ℕ):ℤ)-((i:ℕ):ℤ)),
      Real.exp (-t*|(m:ℝ)|) := by
    rw [sum_image inj]
    refine sum_congr rfl fun j _ => ?_
    unfold fd; push_cast; rw [abs_sub_comm]
  rw [e]
  exact (summable_exp_abs ht).sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

theorem geomZ_nonneg (t : ℝ) : 0 ≤ geomZ t := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem FBanded.mono {A : Matrix (Fin N) (Fin N) ℝ} {C t C' t' : ℝ} (h : FBanded A C t) (hC : C ≤ C')
    (ht : t' ≤ t) : FBanded A C' t' := by
  intro i j
  have d := fd_nonneg i j
  have c0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h i j)) (Real.exp_pos _)
  exact (h i j).trans (mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (c0.trans hC))

theorem FBanded.add {A B : Matrix (Fin N) (Fin N) ℝ} {C D t : ℝ} (hA : FBanded A C t) (hB : FBanded B D t) :
    FBanded (A+B) (C+D) t := fun i j =>
  (abs_add_le _ _).trans ((add_le_add (hA i j) (hB i j)).trans_eq (by ring))

theorem FBanded.sub {A B : Matrix (Fin N) (Fin N) ℝ} {C D t : ℝ} (hA : FBanded A C t) (hB : FBanded B D t) :
    FBanded (A-B) (C+D) t := fun i j =>
  (abs_sub _ _).trans ((add_le_add (hA i j) (hB i j)).trans_eq (by ring))

theorem FBanded.smul {A : Matrix (Fin N) (Fin N) ℝ} {C t : ℝ} (hA : FBanded A C t) (c : ℝ) :
    FBanded (c • A) (|c| * C) t := fun i j => by
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)

theorem fbanded_one {t : ℝ} : FBanded (1 : Matrix (Fin N) (Fin N) ℝ) 1 t := by
  intro i j
  by_cases h : i=j
  · subst h; simp [fd_self]
  · rw [Matrix.one_apply_ne h,abs_zero]; positivity

theorem FBanded.mul {A B : Matrix (Fin N) (Fin N) ℝ} {C D t : ℝ} (hA : FBanded A C t) (hB : FBanded B D t)
    (ht : 0<t) (hC : 0 ≤ C) (hD : 0 ≤ D) : FBanded (A*B) (C*D*geomZ (t/2)) (t/2) := by
  intro i k
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (j : Fin N) : |A i j*B j k| ≤ C*D*Real.exp (-(t/2)*fd i k)*Real.exp (-(t/2)*fd i j) := by
    have tri := fd_tri i j k
    have d1 := fd_nonneg i j; have d2 := fd_nonneg j k
    rw [abs_mul]
    refine (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) (by positivity)).trans ?_
    have ex : Real.exp (-t*fd i j)*Real.exp (-t*fd j k) ≤ Real.exp (-(t/2)*fd i k)*Real.exp (-(t/2)*fd i j) := by
      rw [← Real.exp_add,← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc C*Real.exp (-t*fd i j)*(D*Real.exp (-t*fd j k))=C*D*(Real.exp (-t*fd i j)*Real.exp (-t*fd j k)) := by ring
      _ ≤ C*D*(Real.exp (-(t/2)*fd i k)*Real.exp (-(t/2)*fd i j)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun j _ => b j).trans ?_
  rw [← mul_sum]
  calc _ ≤ C*D*Real.exp (-(t/2)*fd i k)*geomZ (t/2) :=
        mul_le_mul_of_nonneg_left (geom_fin_le (by positivity) i) (by positivity)
    _ = _ := by ring

/-! ### The inverse of `1+εA` -/

/-- Weighted row sum. -/
def rowW (t : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ := ∑ j,|A i j| *Real.exp (t*fd i j)

theorem rowW_nonneg (t : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : 0 ≤ rowW t A i :=
  sum_nonneg fun _ _ => by positivity

theorem FBanded.rowW_le {A : Matrix (Fin N) (Fin N) ℝ} {C t : ℝ} (hA : FBanded A C t) (ht : 0<t) (hC : 0 ≤ C)
    (i : Fin N) : rowW (t/2) A i ≤ C*geomZ (t/2) := by
  unfold rowW
  have b (j : Fin N) : |A i j| *Real.exp (t/2*fd i j) ≤ C*Real.exp (-(t/2)*fd i j) := by
    have e : Real.exp (-t*fd i j)*Real.exp (t/2*fd i j)=Real.exp (-(t/2)*fd i j) := by
      rw [← Real.exp_add]; ring_nf
    calc _ ≤ C*Real.exp (-t*fd i j)*Real.exp (t/2*fd i j) := mul_le_mul_of_nonneg_right (hA i j) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,e]
  refine (sum_le_sum fun j _ => b j).trans ?_
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geom_fin_le (by positivity) i) hC

theorem rowW_mul {t : ℝ} (ht : 0 ≤ t) (A B : Matrix (Fin N) (Fin N) ℝ) {W : ℝ} (hB : ∀ k,rowW t B k ≤ W)
    (i : Fin N) : rowW t (A*B) i ≤ rowW t A i*W := by
  unfold rowW
  have b (k : Fin N) : |(A*B) i k| *Real.exp (t*fd i k) ≤
      ∑ j,|A i j| *Real.exp (t*fd i j)*(|B j k| *Real.exp (t*fd j k)) := by
    rw [Matrix.mul_apply]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    have ex : Real.exp (t*fd i k) ≤ Real.exp (t*fd i j)*Real.exp (t*fd j k) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [fd_tri i j k])
    calc |A i j| *|B j k| *Real.exp (t*fd i k) ≤ |A i j| *|B j k| *(Real.exp (t*fd i j)*Real.exp (t*fd j k)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun k _ => b k).trans ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hB j) (by positivity)

theorem one_add_injective {A : Matrix (Fin N) (Fin N) ℝ} {ε α : ℝ} (hrow : ∀ i,(∑ j,|A i j|) ≤ α)
    (hsm : |ε| * α ≤ 1/2) {v : Fin N → ℝ} (hv : (1+ε • A) *ᵥ v=0) : v=0 := by
  by_contra hne
  have hN : Nonempty (Fin N) := by
    by_contra h; apply hne; funext i; exact absurd ⟨i⟩ h
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image univ (fun j => |v j|) univ_nonempty
  have e : v i=-(ε*∑ j,A i j*v j) := by
    have h2 : v+ε • (A *ᵥ v)=0 := by
      rw [← hv,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
    have := congrFun h2 i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.mulVec,dotProduct] at this
    linarith
  have sb : |∑ j,A i j*v j| ≤ α*|v i| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j,|A i j| * |v i| := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (abs_nonneg _)
      _ = (∑ j,|A i j|) * |v i| := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (abs_nonneg _)
  have b : |v i| ≤ 1/2*|v i| := by
    calc |v i|=|ε| * |∑ j,A i j*v j| := by rw [e,abs_neg,abs_mul]
      _ ≤ |ε| * (α*|v i|) := mul_le_mul_of_nonneg_left sb (abs_nonneg _)
      _ = |ε| * α*|v i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsm (abs_nonneg _)
  have z : v i=0 := abs_eq_zero.1 (by linarith [abs_nonneg (v i)])
  apply hne; funext j
  have := hi j (mem_univ _)
  rw [z,abs_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- **`(1+εA)^{-1}-1` is `O(ε)` and banded.** -/
theorem inv_banded {A : Matrix (Fin N) (Fin N) ℝ} {C t ε : ℝ} (hA : FBanded A C t) (ht : 0<t) (hC : 0 ≤ C)
    (hsm : |ε| * (C*geomZ (t/2)) ≤ 1/2) :
    IsUnit (1+ε • A).det ∧ FBanded ((1+ε • A)⁻¹-1) (2*(|ε| * (C*geomZ (t/2)))) (t/2) := by
  set α := C*geomZ (t/2)
  have hrow (i : Fin N) : (∑ j,|A i j|) ≤ α := by
    refine le_trans ?_ (hA.rowW_le ht hC i)
    unfold rowW
    refine sum_le_sum fun j _ => ?_
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by have := fd_nonneg i j; positivity))
  have hu : IsUnit (1+ε • A).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (one_add_injective hrow hsm hv0)
  refine ⟨hu,?_⟩
  set G := 1+ε • A
  set R := G⁻¹-1
  have hG : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ hu
  have hR : R=-(ε • A)-(ε • A)*R := by
    have h1 : (1+ε • A)*(1+R)=1 := by simp only [R,add_sub_cancel]; exact hG
    rw [mul_add,mul_one,add_mul,one_mul] at h1
    calc R=(1+ε • A+(R+ε • A*R))-1-ε • A-ε • A*R := by abel
      _ = _ := by rw [h1]; abel
  -- the maximal weighted row
  have hrA (i : Fin N) : rowW (t/2) (ε • A) i ≤ |ε| * α := by
    unfold rowW
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.rowW_le ht hC i) (abs_nonneg _)
  have key : ∀ i,rowW (t/2) R i ≤ 2*(|ε| * α) := by
    by_cases hN : Nonempty (Fin N)
    · obtain ⟨i0,-,hi0⟩ := Finset.exists_max_image univ (fun j => rowW (t/2) R j) univ_nonempty
      have top : rowW (t/2) R i0 ≤ |ε| * α+|ε| * α*rowW (t/2) R i0 := by
        have pt (j : Fin N) : |R i0 j| ≤ |(ε • A) i0 j|+|((ε • A)*R) i0 j| := by
          have := congrFun (congrFun hR i0) j
          rw [this,Matrix.sub_apply,Matrix.neg_apply]
          exact (abs_sub _ _).trans (by rw [abs_neg])
        have e : rowW (t/2) R i0 ≤ rowW (t/2) (ε • A) i0+rowW (t/2) ((ε • A)*R) i0 := by
          unfold rowW
          rw [← sum_add_distrib]
          exact sum_le_sum fun j _ => by
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right (pt j) (Real.exp_pos _).le
        have m := rowW_mul (by positivity : (0:ℝ) ≤ t/2) (ε • A) R (fun k => hi0 k (mem_univ _)) i0
        have := hrA i0
        nlinarith [rowW_nonneg (t/2) R i0,rowW_nonneg (t/2) (ε • A) i0]
      intro i
      have r0 := rowW_nonneg (t/2) R i0
      have : rowW (t/2) R i0 ≤ 2*(|ε| * α) := by nlinarith [abs_nonneg ε]
      exact (hi0 i (mem_univ _)).trans this
    · intro i; exact absurd ⟨i⟩ hN
  intro i j
  have k := key i
  have single : |R i j| *Real.exp (t/2*fd i j) ≤ rowW (t/2) R i :=
    single_le_sum (f:=fun j => |R i j| *Real.exp (t/2*fd i j)) (fun _ _ => by positivity) (mem_univ j)
  have e : Real.exp (t/2*fd i j)*Real.exp (-(t/2)*fd i j)=1 := by rw [← Real.exp_add]; ring_nf; simp
  calc |R i j|=|R i j| *Real.exp (t/2*fd i j)*Real.exp (-(t/2)*fd i j) := by rw [mul_assoc,e,mul_one]
    _ ≤ 2*(|ε| * α)*Real.exp (-(t/2)*fd i j) := mul_le_mul_of_nonneg_right (single.trans k) (Real.exp_pos _).le

/-! ### Banded times end-bounded -/

/-- The end form `e^{-σ(i+j)}+e^{-σ(2n-i-j)}` on `Fin (n+1)`. -/
def efm (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : ℝ :=
  Real.exp (-σ*(((i:ℕ):ℝ)+((j:ℕ):ℝ)))+Real.exp (-σ*(2*(n:ℝ)-((i:ℕ):ℝ)-((j:ℕ):ℝ)))

theorem efm_nonneg (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : 0 ≤ efm σ n i j := by unfold efm; positivity

theorem FBanded.mul_end {n : ℕ} {A V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {a C σ : ℝ} (hA : FBanded A a σ)
    (hV : ∀ i j,|V i j| ≤ C*efm σ n i j) (hσ : 0<σ) (ha : 0 ≤ a) (hC : 0 ≤ C) :
    ∀ i j,|(A*V) i j| ≤ a*C*geomZ (σ/2)*efm (σ/2) n i j := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (k : Fin (n+1)) : |A i k*V k j| ≤ a*C*efm (σ/2) n i j*Real.exp (-(σ/2)*fd i k) := by
    rw [abs_mul]
    refine (mul_le_mul (hA i k) (hV k j) (abs_nonneg _) (by positivity)).trans ?_
    have hi := i.isLt; have hk := k.isLt; have hj := j.isLt
    have i0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have k0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
    have j0 : (0:ℝ) ≤ (j:ℕ) := Nat.cast_nonneg _
    have kn : ((k:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : (k:ℕ) ≤ n)
    have jn : ((j:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : (j:ℕ) ≤ n)
    have a1 : ((i:ℕ):ℝ)-(k:ℕ) ≤ fd i k := le_abs_self _
    have a2 : ((k:ℕ):ℝ)-(i:ℕ) ≤ fd i k := by unfold fd; rw [abs_sub_comm]; exact le_abs_self _
    have d0 := fd_nonneg i k
    unfold efm
    have e1 : Real.exp (-σ*fd i k)*Real.exp (-σ*(((k:ℕ):ℝ)+(j:ℕ))) ≤
        Real.exp (-(σ/2)*(((i:ℕ):ℝ)+(j:ℕ)))*Real.exp (-(σ/2)*fd i k) := by
      rw [← Real.exp_add,← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (-σ*fd i k)*Real.exp (-σ*(2*(n:ℝ)-(k:ℕ)-(j:ℕ))) ≤
        Real.exp (-(σ/2)*(2*(n:ℝ)-(i:ℕ)-(j:ℕ)))*Real.exp (-(σ/2)*fd i k) := by
      rw [← Real.exp_add,← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc a*Real.exp (-σ*fd i k)*(C*(Real.exp (-σ*(((k:ℕ):ℝ)+(j:ℕ)))+Real.exp (-σ*(2*(n:ℝ)-(k:ℕ)-(j:ℕ)))))
        = a*C*(Real.exp (-σ*fd i k)*Real.exp (-σ*(((k:ℕ):ℝ)+(j:ℕ)))+
            Real.exp (-σ*fd i k)*Real.exp (-σ*(2*(n:ℝ)-(k:ℕ)-(j:ℕ)))) := by ring
      _ ≤ a*C*(Real.exp (-(σ/2)*(((i:ℕ):ℝ)+(j:ℕ)))*Real.exp (-(σ/2)*fd i k)+
            Real.exp (-(σ/2)*(2*(n:ℝ)-(i:ℕ)-(j:ℕ)))*Real.exp (-(σ/2)*fd i k)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun k _ => b k).trans ?_
  rw [← mul_sum]
  calc _ ≤ a*C*efm (σ/2) n i j*geomZ (σ/2) :=
        mul_le_mul_of_nonneg_left (geom_fin_le (by positivity) i) (by have := efm_nonneg (σ/2) n i j; positivity)
    _ = _ := by ring

end
end SlabHeat3D
