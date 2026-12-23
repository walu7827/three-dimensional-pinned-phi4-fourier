import SlabHeat3D.M4ReadM
import SlabHeat3D.M4ReadTwoTen

/-!
# M4: a two-leg reading meeting an insertion (le:twoleg, a marked leg is new)

propagator.tex, proof of le:twoleg: "If at least one marked leg is new, an unmarked new leg
remains; stacked after time `t`, it gives a bounded map from the label `i` back to a free leg,
so the label `i` may be kept. The marked new leg contributes a harmonic two-time covariance
from `i` to the reading site, whose largest entry is at most `C(1+t+h)^{-14/13}`. The other
marked leg is controlled by its row-stacking norm, and the remaining legs act boundedly."

Two marked slots `s : Fin 2 → Fin j` are read by `readM`; the insertion puts columns `e_k l`
at three slots and sums over the input site `l` (`w_l` carries the reference label `d` at the
inserted slots, as for `insJ`). As for three slots (`M4ReadTwoTen`), the reading is assembled
as `g_i=∑_lk_{il}S_l(A_iw_l)`:

* `two_meet_one` — one marked slot is new (`s 0`), the other reads an old leg; two inserted
  legs stay unread: `stack_synth` (`∑_q(D_IX)_q²≤β_eL_e·κ²·β·∑_l‖w_l‖²`);
* `two_meet_two` — both marked slots are new, one inserted leg stays unread: the site sum is
  taken first (`stack_col`, `∑_q(D_IX)_q²≤β_e·κ²βL_e·∑_l‖w_l‖²`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j m : ℕ}
variable (s : Fin m → Fin j) (hs : Injective s)

/-- **An insertion at a marked slot, after a one-leg operator.** -/
theorem readM_overlap {ι : Type*} (c : Fin m → ι → J → ℝ) (F : Matrix J J ℝ) (d : J) (v : J → ℝ)
    (k : Fin m) (G : Ten J j) (i : ι) (ρ : RestM s → J) :
    readM s hs c (legOp F (s k) (legOp (colMat d v) (s k) G)) (i,ρ)=
      (v ⬝ᵥ F.transpose.mulVec (c k i))*readM s hs (setColM c k fun _ => Pi.single d 1) G (i,ρ) := by
  rw [← ContinuousLinearMap.comp_apply,legOp_mul,readM_legOp,Matrix.transpose_mul]
  simp_rw [← Matrix.mulVec_mulVec,colMat_transpose_mulVec]
  simp only [readM]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k,Fintype.prod_eq_mul_prod_subtype_ne _ k]
  have e : ∀ (g : ι → J → ℝ) (k' : {k' // k' ≠ k}),setColM c k g k'.1=c k'.1 := fun g k' => by
    simp [setColM,k'.2]
  simp only [e]
  simp only [setColM,if_pos rfl,if_true,Pi.smul_apply,smul_eq_mul]
  ring

/-- Insertion at a marked slot, without propagation. -/
theorem readM_insert {ι : Type*} (c : Fin m → ι → J → ℝ) (d : J) (v : J → ℝ) (k : Fin m) (G : Ten J j)
    (i : ι) (ρ : RestM s → J) :
    readM s hs c (legOp (colMat d v) (s k) G) (i,ρ)=
      (v ⬝ᵥ c k i)*readM s hs (setColM c k fun _ => Pi.single d 1) G (i,ρ) := by
  have h := readM_overlap s hs c 1 d v k G i ρ
  rw [legOp_one,ContinuousLinearMap.one_apply,Matrix.transpose_one,Matrix.one_mulVec] at h
  exact h

theorem readM_sum {ι Λ : Type*} [Fintype Λ] (c : Fin m → ι → J → ℝ) (K : Λ → Ten J j)
    (p : ι × (RestM s → J)) :
    readM s hs c (∑ l,K l) p=∑ l,readM s hs c (K l) p := by
  simp only [readM,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
  exact sum_comm

/-- `qReadM` is determined by the reading. -/
theorem qReadM_eq_of_readM {ι : Type*} (d : J) (c c' : Fin m → ι → J → ℝ) (i : ι) (K K' : Ten J j)
    (h : ∀ ρ,readM s hs c K (i,ρ)=readM s hs c' K' (i,ρ)) : qReadM s hs d c i K=qReadM s hs d c' i K' := by
  ext a
  simp only [qReadM_apply,qReadFun,h]

/-- **Assembly**: if the reading of `X` at `(i,ρ)` is `∑_lk_{il}` times the reading with columns
`c'` of `S_lw_l`, and the `S_l` act on the remaining legs, then
`‖D_IX‖²=∑_i‖∑_lk_{il}S_l(A_iw_l)‖²`, `A_i` the reading `c'` put back on the slots. -/
theorem readM_assemble {ι Λ : Type*} [Fintype ι] [Fintype Λ] (d : J) (c c' : Fin m → ι → J → ℝ)
    (X : Ten J j) (k : ι → Λ → ℝ) (S : Λ → Ten J j →L[ℝ] Ten J j) (w : Λ → Ten J j)
    (hS : ∀ l i K,qReadM s hs d c' i (S l K)=S l (qReadM s hs d c' i K))
    (h : ∀ i ρ,readM s hs c X (i,ρ)=∑ l,k i l*readM s hs c' (S l (w l)) (i,ρ)) :
    ∑ q : ι × (RestM s → J),readM s hs c X q^2=∑ i,‖∑ l,k i l • S l (qReadM s hs d c' i (w l))‖^2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← norm_qReadM_sq s hs d c i]
  congr 2
  have e : qReadM s hs d c i X=qReadM s hs d c' i (∑ l,k i l • S l (w l)) := by
    refine qReadM_eq_of_readM s hs d c c' i _ _ fun ρ => ?_
    rw [h,readM_sum]
    exact sum_congr rfl fun l _ => (readM_smulK s hs _ _ _ _).symm
  rw [e,map_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul,hS]

/-- Reading with unit columns at the reference label picks entries: `‖A w‖≤‖w‖`. -/
theorem qReadM_unit_le {ι : Type*} (d : J) (i : ι) (K : Ten J j) :
    ‖qReadM s hs d (fun (_ : Fin m) (_ : ι) => (Pi.single d 1 : J → ℝ)) i K‖^2 ≤ ‖K‖^2 := by
  rw [norm_qReadM_sq,norm_sq_splitM s hs]
  refine sum_le_sum fun ρ _ => ?_
  have e : readM s hs (fun (_ : Fin m) (_ : ι) => (Pi.single d 1 : J → ℝ)) K (i,ρ)=
      K.ofLp ((splitM s hs).symm (fun _ => d,ρ)) := by
    simp only [readM]
    rw [Finset.sum_eq_single (fun _ => d)]
    · simp
    · intro y _ hy
      obtain ⟨k,hk⟩ : ∃ k,y k ≠ d := by
        by_contra h; push_neg at h; exact hy (funext h)
      rw [Finset.prod_eq_zero (mem_univ k) (by simp [Pi.single_apply,hk]),zero_mul]
    · simp
  rw [e]
  exact single_le_sum (f:=fun y : Fin m → J => K.ofLp ((splitM s hs).symm (y,ρ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)

end SlabHeat3D.Tensor

namespace SlabHeat3D.FiniteMin
open Finset

variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]
variable {Z G : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **Only `J` has legs outside the overlap**: the site sum of the squared coefficients first,
`∑_i‖∑_lk_{il}S_lf_l‖²≤σκ∑_l‖f_l‖²` when `∑_ik_{il}²≤κ`. -/
theorem stack_col (S : Λ → Z →L[ℝ] G) (k : ι → Λ → ℝ) {σ κ : ℝ} (hσ : 0 ≤ σ)
    (hS : ∀ w : Λ → Z,‖∑ l,S l (w l)‖^2 ≤ σ*∑ l,‖w l‖^2) (hk : ∀ l,∑ i,k i l^2 ≤ κ) (f : Λ → Z) :
    ∑ i,‖∑ l,k i l • S l (f l)‖^2 ≤ σ*κ*∑ l,‖f l‖^2 := by
  have step : ∀ i,‖∑ l,k i l • S l (f l)‖^2 ≤ σ*∑ l,k i l^2*‖f l‖^2 := by
    intro i
    have e : ∑ l,k i l • S l (f l)=∑ l,S l (k i l • f l) :=
      Finset.sum_congr rfl fun l _ => (map_smul _ _ _).symm
    rw [e]
    refine (hS _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hσ)
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  calc ∑ i,‖∑ l,k i l • S l (f l)‖^2 ≤ ∑ i,σ*∑ l,k i l^2*‖f l‖^2 := Finset.sum_le_sum fun i _ => step i
    _ = σ*∑ l,(∑ i,k i l^2)*‖f l‖^2 := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    _ ≤ σ*∑ l,κ*‖f l‖^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hk l) (sq_nonneg _)) hσ
    _ = σ*κ*∑ l,‖f l‖^2 := by rw [← Finset.mul_sum]; ring

end SlabHeat3D.FiniteMin

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
variable (s : Fin 2 → Fin j) (hs : Injective s)
variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]

/-- **One marked slot is new.** The slot `s 0` meets the insertion, `s 1` reads an old leg
(Bessel family `c 1`), the inserted legs `u₀,u₁` stay unread (one Bessel family `e₁`, one
column of bounded length `e₂`). -/
theorem two_meet_one (d : J) {u0 u1 : Fin j} (hu0 : u0 ∉ Set.range s) (hu1 : u1 ∉ Set.range s)
    (c : Fin 2 → ι → J → ℝ) (e0 e1 e2 : Λ → J → ℝ) (w : Λ → Ten J j) {κ β βe Le : ℝ}
    (hκ : ∀ i l,|e0 l ⬝ᵥ c 0 i| ≤ κ)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ c 1 i)^2 ≤ β*(v ⬝ᵥ v))
    (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) (hLe : 0 ≤ Le)
    (hle : ∀ l,e2 l ⬝ᵥ e2 l ≤ Le) :
    ∑ q : ι × (RestM s → J),readM s hs c
        (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) u0
          (legOp (colMat d (e2 l)) u1 (w l)))) q^2 ≤
      (βe*Le)*κ^2*β*∑ l,‖w l‖^2 := by
  set c'' := setColM c 0 fun _ => (Pi.single d 1 : J → ℝ)
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => (legOp (colMat d (e1 l)) u0).comp (legOp (colMat d (e2 l)) u1)
  rw [readM_assemble s hs d c c'' _ (fun i l => e0 l ⬝ᵥ c 0 i) S w (fun l i K => ?_) (fun i ρ => ?_)]
  · have := stack_synth (fun i => qReadM s hs d c'' i) S (fun i l => e0 l ⬝ᵥ c 0 i) (α:=β*1^(2-1))
      (mul_nonneg hβe hLe) (fun v => ?_) (fun w' => ?_) hκ w
    · simpa using this
    · rw [sum_norm_qReadM s hs,norm_readML_sq]
      refine readM_bessel s hs c'' 1 zero_le_one (by simpa [c'',setColM] using hb) (fun k hk i => ?_) v
      fin_cases k
      · simpa [c'',setColM] using single_length d (le_refl (1:ℝ))
      · exact absurd rfl hk
    · simp only [S,ContinuousLinearMap.comp_apply]
      refine (synth_insert d e1 hβe hbe u0 _).trans ?_
      rw [mul_assoc,mul_sum Finset.univ (fun l => ‖w' l‖^2) Le]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hβe
      exact (norm_insert_le d (e2 l) u1 _).trans (mul_le_mul_of_nonneg_right (hle l) (sq_nonneg _))
  · simp only [S,ContinuousLinearMap.comp_apply]
    rw [qReadM_legOp_rest s hs d c'' i _ hu0,qReadM_legOp_rest s hs d c'' i _ hu1]
  · rw [readM_sum]
    exact sum_congr rfl fun l _ => readM_insert s hs c d (e0 l) 0 _ i ρ

theorem setColM_ed_one (c : Fin 2 → ι → J → ℝ) (d : J) (i : ι) :
    setColM c 0 (fun _ => (Pi.single d 1 : J → ℝ)) 1 i=c 1 i := by simp [setColM]

/-- **Both marked slots are new**, one inserted leg `u` stays unread: the squared entries are
summed over the output site first (`∑_i(e_1·c_1(i))²≤β|e_1|²`). -/
theorem two_meet_two (d : J) {u : Fin j} (hu : u ∉ Set.range s)
    (c : Fin 2 → ι → J → ℝ) (e0 e1 e2 : Λ → J → ℝ) (w : Λ → Ten J j) {κ β βe L : ℝ}
    (hκ : ∀ i l,|e0 l ⬝ᵥ c 0 i| ≤ κ)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ c 1 i)^2 ≤ β*(v ⬝ᵥ v)) (hl : ∀ l,e1 l ⬝ᵥ e1 l ≤ L) (hL : 0 ≤ L)
    (hβ : 0 ≤ β) (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e2 l)^2 ≤ βe*(v ⬝ᵥ v)) :
    ∑ q : ι × (RestM s → J),readM s hs c
        (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) (s 1)
          (legOp (colMat d (e2 l)) u (w l)))) q^2 ≤
      βe*(κ^2*(β*L))*∑ l,‖w l‖^2 := by
  set ed : ι → J → ℝ := fun _ => (Pi.single d 1 : J → ℝ)
  set c'' := setColM (setColM c 0 ed) 1 ed
  have hc'' : c''=fun _ _ => (Pi.single d 1 : J → ℝ) := by
    funext k i; fin_cases k <;> simp [c'',setColM,ed]
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => legOp (colMat d (e2 l)) u
  rw [readM_assemble s hs d c c'' _ (fun i l => (e0 l ⬝ᵥ c 0 i)*(e1 l ⬝ᵥ c 1 i)) S w
    (fun l i K => qReadM_legOp_rest s hs d c'' i _ hu K) (fun i ρ => ?_)]
  · have hA : ∀ i l,qReadM s hs d c'' i (w l)=qReadM s hs d (fun (_ : Fin 2) (_ : ι) => (Pi.single d 1 : J → ℝ)) i (w l) := by
      intro i l; rw [hc'']
    simp only [hA]
    have hk : ∀ l,∑ i,((e0 l ⬝ᵥ c 0 i)*(e1 l ⬝ᵥ c 1 i))^2 ≤ κ^2*(β*L) := by
      intro l
      calc ∑ i,((e0 l ⬝ᵥ c 0 i)*(e1 l ⬝ᵥ c 1 i))^2 ≤ ∑ i,κ^2*(e1 l ⬝ᵥ c 1 i)^2 := by
            refine sum_le_sum fun i _ => ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have := abs_nonneg (e0 l ⬝ᵥ c 0 i)
            rw [← sq_abs]; exact pow_le_pow_left₀ this (hκ i l) 2
        _ = κ^2*∑ i,(e1 l ⬝ᵥ c 1 i)^2 := by rw [mul_sum]
        _ ≤ κ^2*(β*L) := mul_le_mul_of_nonneg_left ((hb _).trans
            (mul_le_mul_of_nonneg_left (hl l) hβ)) (sq_nonneg _)
    have hK : 0 ≤ βe*(κ^2*(β*L)) := mul_nonneg hβe (mul_nonneg (sq_nonneg _) (mul_nonneg hβ hL))
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i1⟩⟩
    · simp only [Finset.univ_eq_empty,Finset.sum_empty]
      exact mul_nonneg hK (sum_nonneg fun _ _ => sq_nonneg _)
    · have hAi : ∀ i l,qReadM s hs d (fun (_ : Fin 2) (_ : ι) => (Pi.single d 1 : J → ℝ)) i (w l)=
          qReadM s hs d (fun (_ : Fin 2) (_ : ι) => (Pi.single d 1 : J → ℝ)) i1 (w l) := by
        intro i l; ext a; simp [qReadM_apply,qReadFun,readM]
      simp only [hAi]
      refine (stack_col S _ hβe (fun w' => synth_insert d e2 hβe hbe u w') hk _).trans ?_
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => qReadM_unit_le s hs d i1 (w l)) hK
  · rw [readM_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [readM_insert s hs c d (e0 l) 0 _ i ρ,readM_insert s hs _ d (e1 l) 1 _ i ρ,setColM_ed_one]
    ring

end SlabHeat3D.Tensor
