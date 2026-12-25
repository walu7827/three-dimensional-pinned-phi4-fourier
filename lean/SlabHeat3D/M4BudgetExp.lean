import SlabHeat3D.Multi194Board

/-!
# M4: the multi-reading budget of R22 is `e^{C(1+N)^3}`

growing.tex, proof of le:gr-coarse: "The Gram constants `e^{C(j+3)^4}` of Lemma le:budget,
permutations and fixed derivatives are within the budget since `d_*=O(k)`". The constant
`budget194 ν k l` of the multi-reading board (`cost194=forwardCost^k·budget194`) sums over the
partitions of `N=k+l` labels a product of block costs. Here: at most `2^{N²}` partitions
(`card_finpartition_le`), the one-leg tail `tailCost r≤e^{T₀+6r}`, the rank prefactor
`(Br^7)^r≤e^{r(B+7r)}`, hence each block `≤e^{X(N)}` with `X` quadratic and the budget
`≤e^{C(1+N)^3}` (`budget194_le_exp`), `C` depending on `ν` only.
-/

namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **At most `2^{N²}` partitions** of a finset of size `N`. -/
theorem card_finpartition_le {α : Type*} [DecidableEq α] (s : Finset α) [Fintype (Finpartition s)] :
    Fintype.card (Finpartition s) ≤ (2^s.card)^s.card := by
  classical
  let f : Finpartition s → (s → s.powerset) := fun P x =>
    ⟨P.part x.1,Finset.mem_powerset.2 (P.le (P.part_mem.2 x.2))⟩
  have hf : Function.Injective f := by
    intro P Q h
    have hp : ∀ x ∈ s,P.part x=Q.part x := fun x hx => by
      have := congrArg (fun g => (g ⟨x,hx⟩ : s.powerset).1) h
      simpa [f] using this
    have sub : ∀ (P Q : Finpartition s),(∀ x ∈ s,P.part x=Q.part x) → P.parts ⊆ Q.parts := by
      intro P Q hpq t ht
      obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts ht
      have has : a ∈ s := P.le ht ha
      rw [← P.part_eq_of_mem ht ha,hpq a has]
      exact Q.part_mem.2 has
    exact Finpartition.ext (Subset.antisymm (sub P Q hp) (sub Q P fun x hx => (hp x hx).symm))
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun,Fintype.card_coe,Finset.card_powerset] using this

variable {ν : ℝ} (p : 0<ν)

/-- `T₀=(2(1+1/δ))^3`, `δ` the slab decay rate. -/
def tail0 (ν : ℝ) : ℝ := (2*(1+1/slabDecayRate ν 1))^3

include p in
theorem tailCost_le_exp (r : ℕ) : SlabHeat3D.tailCost ν 1 r ≤ Real.exp (tail0 ν+6*r) := by
  have δp := slab_decay_pos p (zero_le_one (α:=ℝ))
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have e : 1/rankRate ν 1 r=(r:ℝ)^2/slabDecayRate ν 1 := by unfold rankRate; rw [one_div_div]
  have b1 : 2*(1+1/rankRate ν 1 r) ≤ 2*(1+1/slabDecayRate ν 1)*(1+r)^2 := by
    rw [e]
    have h1 : (r:ℝ)^2/slabDecayRate ν 1 ≤ (1+r)^2*(1/slabDecayRate ν 1) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : (1:ℝ) ≤ (1+r)^2 := by nlinarith
    nlinarith [show (0:ℝ) ≤ 1/slabDecayRate ν 1 by positivity]
  have b0 : 0 ≤ 2*(1+1/rankRate ν 1 r) := by
    rw [e]; positivity
  have b2 : SlabHeat3D.tailCost ν 1 r ≤ tail0 ν*((1+r)^2)^3 := by
    unfold SlabHeat3D.tailCost tail0
    rw [← mul_pow]; exact pow_le_pow_left₀ b0 b1 3
  have b3 : ((1+(r:ℝ))^2)^3 ≤ Real.exp (6*r) := by
    have := Real.add_one_le_exp (r:ℝ)
    have h := pow_le_pow_left₀ (by linarith) this 6
    rw [← Real.exp_nat_mul] at h
    calc ((1+(r:ℝ))^2)^3=(r+1)^6 := by ring
      _ ≤ _ := by simpa using h
  have t0 : tail0 ν ≤ Real.exp (tail0 ν) := by linarith [Real.add_one_le_exp (tail0 ν)]
  have t1 : 0 ≤ tail0 ν := by unfold tail0; have := δp; positivity
  calc SlabHeat3D.tailCost ν 1 r ≤ tail0 ν*((1+r)^2)^3 := b2
    _ ≤ Real.exp (tail0 ν)*Real.exp (6*r) := mul_le_mul t0 b3 (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

/-- The largest rank base among the insertion parameters. -/
def rankB (ν : ℝ) : ℝ := rankBase ν (max 4 (1+6*(1/ν^2))) (slabGreenBound ν 1)

include p in
theorem rankB_nonneg : 0 ≤ rankB ν := by
  have := slab_green_bound_pos p (zero_le_one (α:=ℝ))
  unfold rankB rankBase; positivity

include p in
theorem tail0_nonneg : 0 ≤ tail0 ν := by
  have := slab_decay_pos p (zero_le_one (α:=ℝ)); unfold tail0; positivity

include p in
theorem tailCost_nonneg' (r : ℕ) : 0 ≤ SlabHeat3D.tailCost ν 1 r := by
  have δp := slab_decay_pos p (zero_le_one (α:=ℝ))
  unfold SlabHeat3D.tailCost rankRate
  rw [one_div_div]; positivity

theorem nat_pow_le_exp (r : ℕ) (q : ℕ) : (r:ℝ)^q ≤ Real.exp (q*r) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg r) (show (r:ℝ) ≤ Real.exp r by
    linarith [Real.add_one_le_exp (r:ℝ)]) q
  rwa [← Real.exp_nat_mul] at h

include p in
theorem rankPre_le {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ max 4 (1+6*(1/ν^2))) (r : ℕ) :
    rankPrefactor ν 1 D r ≤ Real.exp (r*(rankB ν+7*r)) := by
  have G := slab_green_bound_pos p (zero_le_one (α:=ℝ))
  have bm : rankBase ν D (slabGreenBound ν 1) ≤ rankB ν := by
    unfold rankB rankBase
    have : 0 ≤ (slabGreenBound ν 1+1)*(3*((1+1/ν^2)*9)^2) := by positivity
    nlinarith
  have b0 : 0 ≤ rankBase ν D (slabGreenBound ν 1) := by unfold rankBase; positivity
  have B0 := rankB_nonneg p
  have hb : rankBase ν D (slabGreenBound ν 1)*(r:ℝ)^7 ≤ Real.exp (rankB ν+7*r) := by
    rw [Real.exp_add]
    exact mul_le_mul (bm.trans (by linarith [Real.add_one_le_exp (rankB ν)]))
      (by simpa using nat_pow_le_exp r 7) (by positivity) (Real.exp_pos _).le
  unfold rankPrefactor
  refine (pow_le_pow_left₀ (by positivity) hb r).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]

include p in
theorem insertion_le_exp (d m : ℕ) :
    insertion194 ν d m ≤ Real.exp ((d+m:ℕ)*(rankB ν+7*(d+m:ℕ))+m*(tail0 ν+6*(d+m:ℕ))) := by
  have hD : (if m=0 then (4:ℝ) else max 4 (1+6*(1/ν^2))) ≤ max 4 (1+6*(1/ν^2)) := by
    split_ifs <;> simp
  have hD0 : (0:ℝ) ≤ (if m=0 then (4:ℝ) else max 4 (1+6*(1/ν^2))) := by
    split_ifs <;> positivity
  unfold insertion194
  have t := tailCost_le_exp p (d+m)
  have t0 := tailCost_nonneg' p (d+m)
  refine (mul_le_mul (rankPre_le p hD0 hD (d+m)) (pow_le_pow_left₀ t0 t m) (pow_nonneg t0 m)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add]

/-- The exponent of one block of size at most `N`. -/
def blockX (ν : ℝ) (N : ℕ) : ℝ :=
  2+((N+2:ℕ)*(rankB ν+7*(N+2:ℕ))+2*(tail0 ν+6*(N+2:ℕ)))+N*(1+(tail0 ν+12*(N+2:ℕ)))

include p in
theorem blockX_nonneg (N : ℕ) : 0 ≤ blockX ν N := by
  have := rankB_nonneg p; have := tail0_nonneg p; unfold blockX; positivity

include p in
theorem block_le_exp {N d : ℕ} (hd : d ≤ N) : blockCost194 ν N d ≤ Real.exp (blockX ν N) := by
  have B0 := rankB_nonneg p
  have T0 := tail0_nonneg p
  set P := ((N+2:ℕ):ℝ)*(rankB ν+7*(N+2:ℕ))+2*(tail0 ν+6*(N+2:ℕ))
  have ins : ∀ m ∈ range 3,insertion194 ν d m ≤ Real.exp P := by
    intro m hm
    have hm2 : m ≤ 2 := by simp at hm; omega
    refine (insertion_le_exp p d m).trans (Real.exp_le_exp.2 ?_)
    have a1 : ((d+m:ℕ):ℝ) ≤ ((N+2:ℕ):ℝ) := by exact_mod_cast (by omega : d+m ≤ N+2)
    have a2 : (m:ℝ) ≤ 2 := by exact_mod_cast hm2
    have a3 : (0:ℝ) ≤ ((d+m:ℕ):ℝ) := Nat.cast_nonneg _
    have a4 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    simp only [P]
    have := mul_le_mul a1 (show rankB ν+7*((d+m:ℕ):ℝ) ≤ rankB ν+7*((N+2:ℕ):ℝ) by linarith) (by positivity) (by positivity)
    have := mul_le_mul a2 (show tail0 ν+6*((d+m:ℕ):ℝ) ≤ tail0 ν+6*((N+2:ℕ):ℝ) by linarith) (by positivity) (by norm_num)
    linarith
  have s3 : (∑ m ∈ range 3,insertion194 ν d m) ≤ Real.exp 2*Real.exp P := by
    refine (sum_le_sum ins).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith [Real.add_one_le_exp (2:ℝ)]) (Real.exp_pos _).le
  have tc := tailCost_le_exp p (2*(N+2))
  have tc0 := tailCost_nonneg' p (2*(N+2))
  have base : 2*SlabHeat3D.tailCost ν 1 (2*(N+2)) ≤ Real.exp (1+(tail0 ν+12*(N+2:ℕ))) := by
    rw [Real.exp_add]
    refine mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) (tc.trans (Real.exp_le_exp.2 ?_)) tc0 (Real.exp_pos _).le
    push_cast; linarith
  have one : 1 ≤ Real.exp (1+(tail0 ν+12*(N+2:ℕ))) := Real.one_le_exp (by positivity)
  have pw : (2*SlabHeat3D.tailCost ν 1 (2*(N+2)))^d ≤ Real.exp (N*(1+(tail0 ν+12*(N+2:ℕ)))) := by
    refine (pow_le_pow_left₀ (by positivity) base d).trans ((pow_le_pow_right₀ one hd).trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]
  have s0 : 0 ≤ ∑ m ∈ range 3,insertion194 ν d m := by
    rcases Nat.eq_zero_or_pos d with h|h
    · subst h
      exact sum_nonneg fun m _ => by
        unfold insertion194
        exact mul_nonneg (rank_prefactor_nonneg p zero_le_one (by split_ifs <;> positivity) _)
          (pow_nonneg (tailCost_nonneg' p _) _)
    · exact sum_nonneg fun m _ => insertion_nonneg194 p h m
  unfold blockCost194
  refine (mul_le_mul s3 pw (pow_nonneg (by linarith) d) (by positivity)).trans (le_of_eq ?_)
  unfold blockX; rw [← Real.exp_add,← Real.exp_add]

include p in
theorem weight_le_exp {α : Type*} [DecidableEq α] {S : Finset α} (q : Finpartition S) :
    weight194 ν q ≤ Real.exp (S.card*blockX ν S.card) := by
  have X0 := blockX_nonneg p S.card
  have h : weight194 ν q ≤ ∏ _b ∈ q.parts,Real.exp (blockX ν S.card) := by
    unfold weight194
    exact prod_le_prod (fun b hb => block_pos194 p (card_pos.mpr (q.nonempty_of_mem_parts hb)))
      (fun b hb => block_le_exp p (card_le_card (q.le hb)))
  rw [prod_const] at h
  refine h.trans ((pow_le_pow_right₀ (Real.one_le_exp X0) q.card_parts_le_card).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul]

/-- The exponent of the budget at `N` labels. -/
def budgetE (ν : ℝ) (N : ℕ) : ℝ := (N:ℝ)^2+2*(N+2:ℕ)+N*blockX ν N

open Classical in
include p in
/-- **The budget of the multi-reading board** at `k+l` labels. -/
theorem budget194_le_budgetE (k l : ℕ) : budget194 ν k l ≤ Real.exp (budgetE ν (k+l)) := by
  set N := k+l
  have cardS : (univ : Finset (Fin k ⊕ Fin l)).card=N := by simp [N]
  have tb : ∀ q ∈ others194 k l,tailBudget194 ν q ≤ Real.exp (2*(N+2:ℕ)+N*blockX ν N) := by
    intro q _
    unfold tailBudget194
    rw [cardS,Real.exp_add]
    refine mul_le_mul ?_ ((weight_le_exp p q).trans (le_of_eq (by rw [cardS]))) (weight_pos194 p q) (Real.exp_pos _).le
    have := nat_pow_le_exp (N+2) 2
    push_cast at this ⊢; linarith
  have cnt : ((others194 k l).card:ℝ) ≤ Real.exp ((N:ℝ)^2) := by
    have c1 : (others194 k l).card ≤ (2^N)^N := by
      have h1 : (others194 k l).card ≤ (univ : Finset (Finpartition (univ : Finset (Fin k ⊕ Fin l)))).card :=
        card_le_card (subset_univ _)
      rw [card_univ] at h1
      have h2 := card_finpartition_le (univ : Finset (Fin k ⊕ Fin l))
      rw [cardS] at h2
      exact h1.trans h2
    have c2 : (((2^N)^N:ℕ):ℝ) ≤ Real.exp ((N:ℝ)^2) := by
      push_cast
      rw [← pow_mul,← sq]
      have : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      refine (pow_le_pow_left₀ (by norm_num) this (N^2)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    exact (Nat.cast_le.2 c1).trans c2
  unfold budget194
  refine (sum_le_sum tb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le).trans (le_of_eq ?_)
  unfold budgetE; rw [← Real.exp_add]; ring_nf

include p in
theorem budgetE_le (N : ℕ) : budgetE ν N ≤ 100*(1+rankB ν+tail0 ν)*((N:ℝ)+1)^3 := by
  have B0 := rankB_nonneg p
  have T0 := tail0_nonneg p
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  unfold budgetE blockX
  push_cast
  nlinarith [pow_nonneg hN 3,pow_nonneg hN 2,mul_nonneg B0 (pow_nonneg hN 2),mul_nonneg B0 hN,
    mul_nonneg T0 (pow_nonneg hN 2),mul_nonneg T0 hN,mul_nonneg B0 (pow_nonneg hN 3),
    mul_nonneg T0 (pow_nonneg hN 3)]

include p in
/-- **`budget194 ν k l≤e^{C(1+k+l)^3}`**, `C` depending on `ν` only. -/
theorem budget194_le_exp (k l : ℕ) :
    budget194 ν k l ≤ Real.exp (100*(1+rankB ν+tail0 ν)*(((k+l:ℕ):ℝ)+1)^3) :=
  (budget194_le_budgetE p k l).trans (Real.exp_le_exp.2 (budgetE_le p (k+l)))

end
end SlabHeat3D.EulerSum
