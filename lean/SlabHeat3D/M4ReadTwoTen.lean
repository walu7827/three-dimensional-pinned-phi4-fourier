import SlabHeat3D.M4Slots
import SlabHeat3D.M4ReadTwo

/-!
# M4: le:gr-read (ii) on degree-`j` tensors

growing.tex, proof of le:gr-read (ii) (see `M4ReadTwo`). After the
propagation of the unread legs is factored out (`read3_vI`), the operator is
`D_IU(t)^{⊗3}E_J`. The overlapping slots are labelled first among the three
marked slots (the slots of `I` are any injective `s`), the input is a family
`w_l` of tensors whose `J`-slots carry the reference label `d`, and
`E_Jw=∑_l(e_l)_{J_1}⋯w_l` inserts the columns at the site `l`. Each case
reduces by `read3_assemble` to `g_i=∑_lk_{il}S_l(A_iw_l)`:

* `gr_read_two_b` — `|J|=2`, `r=1` (one remaining `J`-leg `u`): `stack_synth`;
* `gr_read_two_a` — `|J|=3`, `r=1` (two remaining `J`-legs): `stack_synth`,
  the synthesis at two legs by one Bessel family and one bounded column;
* `gr_read_two_c` — `|J|=3`, `r=2`: `stack_synth`;
* `gr_read_two_d` — `|J|=2`, `r=2` (`J⊂I`): `stack_sum`;
* `gr_read_two_e` — `J=I`: `schur_sites`.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
variable (s : Fin 3 → Fin j) (hs : Injective s)

/-- `U(t)^{⊗3}` on the marked slots. -/
noncomputable def u3 (F : Matrix J J ℝ) (K : Ten J j) : Ten J j :=
  legOp F (s 0) (legOp F (s 1) (legOp F (s 2) K))

theorem sum_norm_qRead {ι : Type*} [Fintype ι] (d : J) (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ∑ i,‖qRead s d c i K‖^2=∑ q : ι × (Rest s → J),read3 s hs c K q^2 := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => norm_qRead s hs d c i K

theorem single_length (d : J) {L : ℝ} (hL : 1 ≤ L) : (Pi.single d 1 : J → ℝ) ⬝ᵥ Pi.single d 1 ≤ L := by
  simpa [dotProduct,Pi.single_apply] using hL

variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]

/-- **Case `|J|=2`, `r=1`**: one overlapping slot `s₀` and one remaining
`J`-leg `u`. "read the non-overlapping `I`-legs, stack by `(i,l)`, multiply by
one maximal entry and synthesize the non-overlapping `J`-legs at `l`". -/
theorem gr_read_two_b (d : J) {u : Fin j} (hu : u ∉ Set.range s) (F : Matrix J J ℝ)
    (c : Fin 3 → ι → J → ℝ) (e0 e1 : Λ → J → ℝ) (w : Λ → Ten J j) {κ β L βe : ℝ}
    (hκ : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c 0 i)| ≤ κ)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c 1 i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ i,F.transpose.mulVec (c 2 i) ⬝ᵥ F.transpose.mulVec (c 2 i) ≤ L)
    (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) u (w l)))) q^2 ≤
      βe*κ^2*(β*L^2)*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set c'' := setCol c' 0 fun _ => (Pi.single d 1 : J → ℝ)
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => legOp (colMat d (e1 l)) u
  rw [read3_assemble s hs d c c'' _ (fun i l => e0 l ⬝ᵥ c' 0 i) S w
    (fun l i K => qRead_legOp_rest s d c'' i _ hu K) (fun i ρ => ?_)]
  · refine stack_synth (fun i => qRead s d c'' i) S _ hβe (fun v => ?_) (fun w' => ?_) hκ w
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' 1 (by linarith) (by simpa [c'',setCol] using hb) (fun k hk i => ?_) v
      fin_cases k
      · simpa [c'',setCol] using single_length d hL1
      · exact absurd rfl hk
      · simpa [c'',setCol] using hl i
    · exact synth_insert d e1 hβe hbe u w'
  · simp only [u3]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    exact sum_congr rfl fun l _ => read3_insert s hs c' d (e0 l) 0 _ i ρ

/-- **Case `|J|=3`, `r=1`**: one overlapping slot and two remaining `J`-legs
`u₀,u₁` at the same site; the synthesis is one Bessel family (`e₁`) and one
column of bounded length (`e₂`). -/
theorem gr_read_two_a (d : J) {u0 u1 : Fin j} (hu0 : u0 ∉ Set.range s) (hu1 : u1 ∉ Set.range s)
    (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ) (e0 e1 e2 : Λ → J → ℝ) (w : Λ → Ten J j) {κ β L βe Le : ℝ}
    (hκ : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c 0 i)| ≤ κ)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c 1 i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ i,F.transpose.mulVec (c 2 i) ⬝ᵥ F.transpose.mulVec (c 2 i) ≤ L)
    (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) (hLe : 0 ≤ Le)
    (hle : ∀ l,e2 l ⬝ᵥ e2 l ≤ Le) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) u0
          (legOp (colMat d (e2 l)) u1 (w l))))) q^2 ≤
      (βe*Le)*κ^2*(β*L^2)*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set c'' := setCol c' 0 fun _ => (Pi.single d 1 : J → ℝ)
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => (legOp (colMat d (e1 l)) u0).comp (legOp (colMat d (e2 l)) u1)
  rw [read3_assemble s hs d c c'' _ (fun i l => e0 l ⬝ᵥ c' 0 i) S w (fun l i K => ?_) (fun i ρ => ?_)]
  · refine stack_synth (fun i => qRead s d c'' i) S _ (mul_nonneg hβe hLe) (fun v => ?_) (fun w' => ?_) hκ w
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' 1 (by linarith) (by simpa [c'',setCol] using hb) (fun k hk i => ?_) v
      fin_cases k
      · simpa [c'',setCol] using single_length d hL1
      · exact absurd rfl hk
      · simpa [c'',setCol] using hl i
    · simp only [S,ContinuousLinearMap.comp_apply]
      refine (synth_insert d e1 hβe hbe u0 _).trans ?_
      rw [mul_assoc,mul_sum Finset.univ (fun l => ‖w' l‖^2) Le]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hβe
      exact (norm_insert_le d (e2 l) u1 _).trans (mul_le_mul_of_nonneg_right (hle l) (sq_nonneg _))
  · simp only [S,ContinuousLinearMap.comp_apply]
    rw [qRead_legOp_rest s d c'' i _ hu0,qRead_legOp_rest s d c'' i _ hu1]
  · simp only [u3,S,ContinuousLinearMap.comp_apply]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    exact sum_congr rfl fun l _ => read3_insert s hs c' d (e0 l) 0 _ i ρ

theorem setCol_ed_one {ι : Type*} (c : Fin 3 → ι → J → ℝ) (d : J) (i : ι) :
    setCol c 0 (fun _ => (Pi.single d 1 : J → ℝ)) 1 i=c 1 i := by simp [setCol]

/-- **Case `|J|=3`, `r=2`**: two overlapping slots and one remaining `J`-leg. -/
theorem gr_read_two_c (d : J) {u : Fin j} (hu : u ∉ Set.range s) (F : Matrix J J ℝ)
    (c : Fin 3 → ι → J → ℝ) (e0 e1 e2 : Λ → J → ℝ) (w : Λ → Ten J j) {κ0 κ1 β βe : ℝ}
    (hκ0 : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c 0 i)| ≤ κ0)
    (hκ1 : ∀ i l,|e1 l ⬝ᵥ F.transpose.mulVec (c 1 i)| ≤ κ1)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c 2 i))^2 ≤ β*(v ⬝ᵥ v))
    (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e2 l)^2 ≤ βe*(v ⬝ᵥ v)) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) (s 1)
          (legOp (colMat d (e2 l)) u (w l))))) q^2 ≤
      βe*(κ0*κ1)^2*(β*1^2)*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set ed : ι → J → ℝ := fun _ => (Pi.single d 1 : J → ℝ)
  set c'' := setCol (setCol c' 0 ed) 1 ed
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => legOp (colMat d (e2 l)) u
  rw [read3_assemble s hs d c c'' _ (fun i l => (e0 l ⬝ᵥ c' 0 i)*(e1 l ⬝ᵥ c' 1 i)) S w
    (fun l i K => qRead_legOp_rest s d c'' i _ hu K) (fun i ρ => ?_)]
  · refine stack_synth (fun i => qRead s d c'' i) S _ hβe (fun v => ?_) (fun w' => ?_) (fun i l => ?_) w
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' 2 (by norm_num) (by simpa [c'',setCol] using hb) (fun k hk i => ?_) v
      fin_cases k
      · simpa [c'',setCol,ed] using single_length d (le_refl (1:ℝ))
      · simpa [c'',setCol,ed] using single_length d (le_refl (1:ℝ))
      · exact absurd rfl hk
    · exact synth_insert d e2 hβe hbe u w'
    · rw [abs_mul]
      exact mul_le_mul (hκ0 i l) (hκ1 i l) (abs_nonneg _) ((abs_nonneg _).trans (hκ0 i l))
  · simp only [u3]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [read3_insert s hs c' d (e0 l) 0 _ i ρ,read3_insert s hs _ d (e1 l) 1 _ i ρ,setCol_ed_one]
    ring

/-- **Case `|J|=2`, `r=2`** (`J⊂I`): "stack by `(i,l)` and sum over `l`, each
row product having norm at most `Cϱ(t)`". -/
theorem gr_read_two_d (d : J) (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ) (e0 e1 : Λ → J → ℝ)
    (w : Λ → Ten J j) {μ β βe L : ℝ} (hβe : 0 ≤ βe) (hL : 0 ≤ L)
    (hμ : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c 0 i)| ≤ μ)
    (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v))
    (hl : ∀ i,F.transpose.mulVec (c 1 i) ⬝ᵥ F.transpose.mulVec (c 1 i) ≤ L)
    (hb : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c 2 i))^2 ≤ β*(v ⬝ᵥ v)) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s 0) (legOp (colMat d (e1 l)) (s 1) (w l)))) q^2 ≤
      (μ^2*(βe*L))*(β*1^2)*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set ed : ι → J → ℝ := fun _ => (Pi.single d 1 : J → ℝ)
  set c'' := setCol (setCol c' 0 ed) 1 ed
  have hK : 0 ≤ μ^2*(βe*L) := mul_nonneg (sq_nonneg _) (mul_nonneg hβe hL)
  rw [read3_assemble s hs d c c'' _ (fun i l => (e0 l ⬝ᵥ c' 0 i)*(e1 l ⬝ᵥ c' 1 i))
    (fun _ => ContinuousLinearMap.id ℝ _) w (fun l i K => rfl) (fun i ρ => ?_)]
  · simp only [ContinuousLinearMap.id_apply]
    have h := stack_sum (κ:=Real.sqrt (μ^2*(βe*L))) (α:=β*1^2) (fun i => qRead s d c'' i)
      (fun i l => (e0 l ⬝ᵥ c' 0 i)*(e1 l ⬝ᵥ c' 1 i)) (fun v => ?_) (fun i => ?_) w
    · rwa [Real.sq_sqrt hK] at h
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' 2 (by norm_num) (by simpa [c'',setCol] using hb) (fun k hk i => ?_) v
      fin_cases k
      · simpa [c'',setCol,ed] using single_length d (le_refl (1:ℝ))
      · simpa [c'',setCol,ed] using single_length d (le_refl (1:ℝ))
      · exact absurd rfl hk
    · rw [Real.sq_sqrt hK]
      refine double_row_sq _ _ (fun l => hμ i l) ?_
      have := hbe (c' 1 i)
      simp only [dotProduct_comm (c' 1 i)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hl i) hβe)
  · simp only [u3,ContinuousLinearMap.id_apply]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [read3_insert s hs c' d (e0 l) 0 _ i ρ,read3_insert s hs _ d (e1 l) 1 _ i ρ,setCol_ed_one]
    ring

/-- **Case `J=I`**: "the kernel is an entrywise product of three entries and
(i) applies" (one maximal entry, two square sums; Schur over the sites). -/
theorem gr_read_two_e (d : J) (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ) (e : Fin 3 → Λ → J → ℝ)
    (w : Λ → Ten J j) {μ β βe L Le : ℝ} (hμ0 : 0 ≤ μ) (hβ : 0 ≤ β) (hβe : 0 ≤ βe) (hL : 0 ≤ L) (hLe : 0 ≤ Le)
    (hμ : ∀ i l,|e 0 l ⬝ᵥ F.transpose.mulVec (c 0 i)| ≤ μ)
    (hbe : ∀ k : Fin 3,∀ v : J → ℝ,∑ l,(v ⬝ᵥ e k l)^2 ≤ βe*(v ⬝ᵥ v))
    (hl : ∀ k i,F.transpose.mulVec (c k i) ⬝ᵥ F.transpose.mulVec (c k i) ≤ L)
    (hb : ∀ k : Fin 3,∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k i))^2 ≤ β*(v ⬝ᵥ v))
    (hle : ∀ k l,e k l ⬝ᵥ e k l ≤ Le) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e 0 l)) (s 0) (legOp (colMat d (e 1 l)) (s 1)
          (legOp (colMat d (e 2 l)) (s 2) (w l))))) q^2 ≤
      (μ*(βe*L))*(μ*(β*Le))*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set ed : ι → J → ℝ := fun _ => (Pi.single d 1 : J → ℝ)
  set c'' := setCol (setCol (setCol c' 0 ed) 1 ed) 2 ed
  set m : Fin 3 → ι → Λ → ℝ := fun k i l => e k l ⬝ᵥ c' k i
  rw [read3_assemble s hs d c c'' _ (fun i l => m 0 i l*m 1 i l*m 2 i l)
    (fun _ => ContinuousLinearMap.id ℝ _) w (fun l i K => rfl) (fun i ρ => ?_)]
  · simp only [ContinuousLinearMap.id_apply]
    have hc'' : ∀ k i,c'' k i=Pi.single d 1 := fun k i => by fin_cases k <;> simp [c'',setCol,ed]
    set f : Λ → Ten J j := fun l => qRead s d (fun _ (_ : Unit) => (Pi.single d 1 : J → ℝ)) () (w l)
    have hf : ∀ i l,qRead s d c'' i (w l)=f l := fun i l => by simp only [qRead,f,hc'']
    have hA : ∀ K,‖qRead s d (fun _ (_ : Unit) => (Pi.single d 1 : J → ℝ)) () K‖ ≤ ‖K‖ := by
      intro K
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [norm_qRead s hs,norm_sq_splitE s hs]
      refine sum_le_sum fun ρ _ => ?_
      rw [read3_unit s hs (fun _ => d) K ρ]
      exact single_le_sum (f:=fun y => K.ofLp ((splitE s hs).symm (y,ρ))^2) (fun _ _ => sq_nonneg _) (mem_univ _)
    simp only [hf]
    have hR0 : 0 ≤ μ*(βe*L) := mul_nonneg hμ0 (mul_nonneg hβe hL)
    refine (schur_sites (R':=μ*(β*Le)) _ hR0 (fun i => ?_) (fun l => ?_) f).trans ?_
    · refine triple_row_sum (fun l => m 0 i l) (fun l => m 1 i l) (fun l => m 2 i l) hμ0
        (mul_nonneg hβe hL) (fun l => hμ i l) ?_ ?_
      · have := hbe 1 (c' 1 i); simp only [dotProduct_comm (c' 1 i)] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hl 1 i) hβe)
      · have := hbe 2 (c' 2 i); simp only [dotProduct_comm (c' 2 i)] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hl 2 i) hβe)
    · refine triple_row_sum (fun i => m 0 i l) (fun i => m 1 i l) (fun i => m 2 i l) hμ0
        (mul_nonneg hβ hLe) (fun i => hμ i l) ?_ ?_
      · exact (hb 1 (e 1 l)).trans (mul_le_mul_of_nonneg_left (hle 1 l) hβ)
      · exact (hb 2 (e 2 l)).trans (mul_le_mul_of_nonneg_left (hle 2 l) hβ)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (mul_nonneg hR0 (mul_nonneg hμ0 (mul_nonneg hβ hLe)))
      exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2
  · simp only [u3,ContinuousLinearMap.id_apply]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [read3_insert s hs c' d (e 0 l) 0 _ i ρ,read3_insert s hs _ d (e 1 l) 1 _ i ρ,
      read3_insert s hs _ d (e 2 l) 2 _ i ρ]
    simp only [setCol,m]
    simp
    ring

end SlabHeat3D.Tensor
