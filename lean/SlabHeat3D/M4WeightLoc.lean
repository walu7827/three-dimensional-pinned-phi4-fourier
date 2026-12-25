import SlabHeat3D.M4Locality

/-!
# M4, le:dir-return: exponential row and column sums

directional.tex le:dir-return, proof: "Every output leg now carries a factor `S`, each with exponential
row and column sums bounded by a fixed constant". `RLoc d A μ κ` says that the weighted row and column
sums `∑_j|A_{ij}|e^{μd(i,j)}`, `∑_i|A_{ij}|e^{μd(i,j)}` are at most `κ`. For a metric `d` this class is
closed under sums, scalar multiples, transposes and products (`κ` multiplies, the rate `μ` is kept),
contains the identity with `κ=1`, and gives the entry bound `|A_{ij}|\le κe^{-μd(i,j)}`; an entry bound at a
larger rate gives it back (`rloc_of_entry`). On the slab we use `d=coordDist` (`coordRLoc`), blocks
(`rloc_fromBlocks`) and diagonals.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section abstract
variable {X : Type*} [Fintype X] [DecidableEq X] (d : X → X → ℝ)

/-- Weighted row and column sums at most `κ`. -/
def RLoc (A : Matrix X X ℝ) (μ κ : ℝ) : Prop :=
  (∀ i,∑ j,|A i j| *Real.exp (μ*d i j) ≤ κ) ∧ (∀ j,∑ i,|A i j| *Real.exp (μ*d i j) ≤ κ)

variable {d}

theorem rloc_entry {A : Matrix X X ℝ} {μ κ : ℝ} (hA : RLoc d A μ κ) (i j : X) :
    |A i j| ≤ κ*Real.exp (-(μ*d i j)) := by
  have h1 : |A i j| *Real.exp (μ*d i j) ≤ κ :=
    (single_le_sum (f:=fun j => |A i j| *Real.exp (μ*d i j)) (fun _ _ => by positivity) (mem_univ j)).trans (hA.1 i)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact h1

theorem rloc_nonneg [Nonempty X] {A : Matrix X X ℝ} {μ κ : ℝ} (hA : RLoc d A μ κ) : 0 ≤ κ := by
  obtain ⟨i⟩ := ‹Nonempty X›
  exact (sum_nonneg fun j _ => by positivity).trans (hA.1 i)

theorem rloc_mono {A : Matrix X X ℝ} {μ κ κ' : ℝ} (hA : RLoc d A μ κ) (h : κ ≤ κ') : RLoc d A μ κ' :=
  ⟨fun i => (hA.1 i).trans h,fun j => (hA.2 j).trans h⟩

theorem rloc_add {A B : Matrix X X ℝ} {μ κ κ' : ℝ} (hA : RLoc d A μ κ) (hB : RLoc d B μ κ') :
    RLoc d (A+B) μ (κ+κ') := by
  constructor
  · intro i
    refine le_trans ?_ (add_le_add (hA.1 i) (hB.1 i))
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [add_apply,← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  · intro j
    refine le_trans ?_ (add_le_add (hA.2 j) (hB.2 j))
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [add_apply,← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

theorem rloc_smul {A : Matrix X X ℝ} {μ κ : ℝ} (c : ℝ) (hA : RLoc d A μ κ) : RLoc d (c • A) μ (|c| *κ) := by
  constructor
  · intro i
    simp only [smul_apply,smul_eq_mul,abs_mul,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.1 i) (abs_nonneg c)
  · intro j
    simp only [smul_apply,smul_eq_mul,abs_mul,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.2 j) (abs_nonneg c)

theorem rloc_neg {A : Matrix X X ℝ} {μ κ : ℝ} (hA : RLoc d A μ κ) : RLoc d (-A) μ κ := by
  constructor
  · intro i; simpa only [neg_apply,abs_neg] using hA.1 i
  · intro j; simpa only [neg_apply,abs_neg] using hA.2 j

theorem rloc_sub {A B : Matrix X X ℝ} {μ κ κ' : ℝ} (hA : RLoc d A μ κ) (hB : RLoc d B μ κ') :
    RLoc d (A-B) μ (κ+κ') := by
  rw [sub_eq_add_neg]; exact rloc_add hA (rloc_neg hB)

theorem rloc_transpose (hs : ∀ i j,d i j=d j i) {A : Matrix X X ℝ} {μ κ : ℝ} (hA : RLoc d A μ κ) :
    RLoc d Aᵀ μ κ := by
  constructor
  · intro i
    simp only [transpose_apply]
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => by rw [hs])) (hA.2 i)
  · intro j
    simp only [transpose_apply]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [hs])) (hA.1 j)

theorem rloc_one (hd0 : ∀ i,d i i=0) (μ : ℝ) : RLoc d (1 : Matrix X X ℝ) μ 1 := by
  constructor
  · intro i
    rw [sum_eq_single i (fun b _ hb => by simp [one_apply_ne' hb]) (by simp)]
    simp [hd0]
  · intro j
    rw [sum_eq_single j (fun b _ hb => by simp [one_apply_ne hb]) (by simp)]
    simp [hd0]

theorem rloc_mul (htri : ∀ i j k,d i k ≤ d i j+d j k) {A B : Matrix X X ℝ} {μ κ κ' : ℝ} (hμ : 0 ≤ μ)
    (hA : RLoc d A μ κ) (hB : RLoc d B μ κ') (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') : RLoc d (A*B) μ (κ*κ') := by
  have pt : ∀ i j l,|A i l*B l j| *Real.exp (μ*d i j) ≤
      (|A i l| *Real.exp (μ*d i l))*(|B l j| *Real.exp (μ*d l j)) := by
    intro i j l
    rw [abs_mul]
    have e : Real.exp (μ*d i j) ≤ Real.exp (μ*d i l)*Real.exp (μ*d l j) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := htri i l j; nlinarith
    calc |A i l| *|B l j| *Real.exp (μ*d i j) ≤ |A i l| *|B l j| *(Real.exp (μ*d i l)*Real.exp (μ*d l j)) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring
  have ent : ∀ i j,|(A*B) i j| *Real.exp (μ*d i j) ≤
      ∑ l,(|A i l| *Real.exp (μ*d i l))*(|B l j| *Real.exp (μ*d l j)) := by
    intro i j
    rw [mul_apply]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun l _ => pt i j l
  constructor
  · intro i
    calc ∑ j,|(A*B) i j| *Real.exp (μ*d i j)
        ≤ ∑ j,∑ l,(|A i l| *Real.exp (μ*d i l))*(|B l j| *Real.exp (μ*d l j)) := sum_le_sum fun j _ => ent i j
      _ = ∑ l,(|A i l| *Real.exp (μ*d i l))*∑ j,|B l j| *Real.exp (μ*d l j) := by
          rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ l,(|A i l| *Real.exp (μ*d i l))*κ' :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hB.1 l) (by positivity)
      _ = (∑ l,|A i l| *Real.exp (μ*d i l))*κ' := by rw [sum_mul]
      _ ≤ κ*κ' := mul_le_mul_of_nonneg_right (hA.1 i) hκ'
  · intro j
    calc ∑ i,|(A*B) i j| *Real.exp (μ*d i j)
        ≤ ∑ i,∑ l,(|A i l| *Real.exp (μ*d i l))*(|B l j| *Real.exp (μ*d l j)) := sum_le_sum fun i _ => ent i j
      _ = ∑ l,(∑ i,|A i l| *Real.exp (μ*d i l))*(|B l j| *Real.exp (μ*d l j)) := by
          rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ l,κ*(|B l j| *Real.exp (μ*d l j)) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hA.2 l) (by positivity)
      _ = κ*∑ l,|B l j| *Real.exp (μ*d l j) := by rw [mul_sum]
      _ ≤ κ*κ' := mul_le_mul_of_nonneg_left (hB.2 j) hκ

theorem rloc_pow (hd0 : ∀ i,d i i=0) (htri : ∀ i j k,d i k ≤ d i j+d j k) {A : Matrix X X ℝ} {μ κ : ℝ}
    (hμ : 0 ≤ μ) (hA : RLoc d A μ κ) (hκ : 0 ≤ κ) (k : ℕ) : RLoc d (A^k) μ (κ^k) := by
  induction k with
  | zero => simpa using rloc_one hd0 μ
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact rloc_mul htri hμ ih hA (pow_nonneg hκ k) hκ

theorem rloc_sum {ι : Type*} (s : Finset ι) {A : ι → Matrix X X ℝ} {μ : ℝ} {κ : ι → ℝ}
    (hA : ∀ i ∈ s,RLoc d (A i) μ (κ i)) : RLoc d (∑ i ∈ s,A i) μ (∑ i ∈ s,κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun i => by simp,fun j => by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact rloc_add (hA a (mem_insert_self a s)) (ih fun i hi => hA i (mem_insert_of_mem hi))

/-- **An entry bound at a larger rate gives the weighted sums.** -/
theorem rloc_of_entry {A : Matrix X X ℝ} {Q μ μ' S : ℝ} (hQ : 0 ≤ Q) (hA : ∀ i j,|A i j| ≤ Q*Real.exp (-(μ'*d i j)))
    (hr : ∀ i,∑ j,Real.exp (-((μ'-μ)*d i j)) ≤ S) (hc : ∀ j,∑ i,Real.exp (-((μ'-μ)*d i j)) ≤ S) :
    RLoc d A μ (Q*S) := by
  have pt : ∀ i j,|A i j| *Real.exp (μ*d i j) ≤ Q*Real.exp (-((μ'-μ)*d i j)) := by
    intro i j
    refine (mul_le_mul_of_nonneg_right (hA i j) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc,← Real.exp_add]; ring_nf
  constructor
  · intro i
    refine (sum_le_sum fun j _ => pt i j).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hr i) hQ
  · intro j
    refine (sum_le_sum fun i _ => pt i j).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hc j) hQ

end abstract

/-! ### On the slab: energy coordinates -/

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem coordDist_symm (a b : J) : coordDist a b=coordDist b a := by
  unfold coordDist slabDistance; rw [slab_steps_symm]

theorem coordDist_nonneg (a b : J) : 0 ≤ coordDist a b := by
  unfold coordDist slabDistance; exact Nat.cast_nonneg _

/-- Weighted row and column sums for the coordinate distance. -/
abbrev CLoc (A : Matrix J J ℝ) (μ κ : ℝ) : Prop := RLoc (coordDist (n:=n) (M:=M)) A μ κ

theorem cloc_mul {A B : Matrix J J ℝ} {μ κ κ' : ℝ} (hμ : 0 ≤ μ) (hA : CLoc A μ κ) (hB : CLoc B μ κ')
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') : CLoc (A*B) μ (κ*κ') :=
  rloc_mul (fun a b c => coordDist_tri a b c) hμ hA hB hκ hκ'

theorem cloc_pow {A : Matrix J J ℝ} {μ κ : ℝ} (hμ : 0 ≤ μ) (hA : CLoc A μ κ) (hκ : 0 ≤ κ) (k : ℕ) :
    CLoc (A^k) μ (κ^k) :=
  rloc_pow (fun a => coordDist_self a) (fun a b c => coordDist_tri a b c) hμ hA hκ k

theorem cloc_transpose {A : Matrix J J ℝ} {μ κ : ℝ} (hA : CLoc A μ κ) : CLoc Aᵀ μ κ :=
  rloc_transpose (fun a b => coordDist_symm a b) hA

theorem cloc_one (μ : ℝ) : CLoc (1 : Matrix J J ℝ) μ 1 := rloc_one (fun a => coordDist_self a) μ

/-- Entry bounds `Qe^{-μ'dist}` give the weighted sums at any rate `μ<μ'`. -/
theorem cloc_of_entry {A : Matrix J J ℝ} {Q μ μ' : ℝ} (hQ : 0 ≤ Q) (hμ : μ<μ')
    (hA : ∀ a b,|A a b| ≤ Q*Real.exp (-(μ'*coordDist a b))) :
    CLoc A μ (Q*(2*(2*(1+1/(μ'-μ)))^3)) := by
  have hs : 0<μ'-μ := by linarith
  refine rloc_of_entry hQ hA (fun a => ?_) (fun b => ?_)
  · have := coord_exponential_sum a hs
    simpa only [neg_mul] using this
  · have := coord_exponential_sum b hs
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => by rw [coordDist_symm])) ?_
    simpa only [neg_mul] using this

/-- **Blocks.** Site-matrices with entry bounds `Qe^{-μ'dist}` form a `CLoc` block matrix. -/
theorem cloc_fromBlocks {A B C D : Matrix I I ℝ} {Q μ μ' : ℝ} (hQ : 0 ≤ Q) (hμ : μ<μ')
    (hA : ∀ i k,|A i k| ≤ Q*Real.exp (-(μ'*slabDistance i k)))
    (hB : ∀ i k,|B i k| ≤ Q*Real.exp (-(μ'*slabDistance i k)))
    (hC : ∀ i k,|C i k| ≤ Q*Real.exp (-(μ'*slabDistance i k)))
    (hD : ∀ i k,|D i k| ≤ Q*Real.exp (-(μ'*slabDistance i k))) :
    CLoc (fromBlocks A B C D) μ (Q*(2*(2*(1+1/(μ'-μ)))^3)) := by
  refine cloc_of_entry hQ hμ fun a b => ?_
  cases a with
  | inl i => cases b with
    | inl k => simpa [coordDist,coordSite] using hA i k
    | inr k => simpa [coordDist,coordSite] using hB i k
  | inr i => cases b with
    | inl k => simpa [coordDist,coordSite] using hC i k
    | inr k => simpa [coordDist,coordSite] using hD i k

/-- A diagonal on the coordinates. -/
theorem cloc_diagonal {f : J → ℝ} {F : ℝ} (hf : ∀ a,|f a| ≤ F) (μ : ℝ) : CLoc (diagonal f) μ F := by
  constructor
  · intro a
    rw [sum_eq_single a (fun b _ hb => by simp [diagonal_apply_ne _ (Ne.symm hb)]) (by simp)]
    simp only [diagonal_apply_eq,coordDist_self,mul_zero,Real.exp_zero,mul_one]; exact hf a
  · intro b
    rw [sum_eq_single b (fun a _ ha => by simp [diagonal_apply_ne _ ha]) (by simp)]
    simp only [diagonal_apply_eq,coordDist_self,mul_zero,Real.exp_zero,mul_one]; exact hf b

end
end SlabHeat3D
