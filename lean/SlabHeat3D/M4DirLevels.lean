import SlabHeat3D.M4DirMainP1

/-!
# M4, pr:dir-energy: the energy along the recursion

directional.tex, proof of pr:dir-energy: "use on `[r_0',r_1]` the weight of le:dir-strict at remaining
time `t=r_1-r`, with `\mathcal H(r)=\sum_i⟨\mathcal S_{j_i}(r_1-r)⟩_{Z_i(r)}`. Differentiate with
eq:dir-sum." With a symmetric weight `S`,
`∂_r⟨S(r_1-r)^{⊗j}Z(r),Z(r)⟩=-\sum_hW_h(S')+2⟨\mathcal SZ,Z'⟩` (`wEnergy_deriv`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem coord_deriv {Z : ℝ → Ten J j} {Z' : Ten J j} {r : ℝ} (hZ : HasDerivAt Z Z' r) (b : Fin j → J) :
    HasDerivAt (fun r => (Z r).ofLp b) (Z'.ofLp b) r := by
  have := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin j → J => ℝ) b).hasFDerivAt.comp_hasDerivAt r hZ
  simpa using this

theorem inner_coord (T : Fin j → Matrix J J ℝ) (X Y : Ten J j) :
    inner ℝ (prodOp T X) Y=∑ a,∑ b,(∏ h,T h (a h) (b h))*X.ofLp b*Y.ofLp a := by
  simp only [PiLp.inner_apply,prodOp_apply,rinner,sum_mul]

/-- **The weighted energy along a path, with the weight at remaining time.** -/
theorem wEnergy_deriv {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {r1 r : ℝ} (hS : EDeriv S S' (r1-r))
    (hsym : (S (r1-r))ᵀ=S (r1-r)) {Z : ℝ → Ten J j} {Z' : Ten J j} (hZ : HasDerivAt Z Z' r) :
    HasDerivAt (fun r => inner ℝ (prodOp (fun _ => S (r1-r)) (Z r)) (Z r))
      (-∑ h,wLeg (S (r1-r)) h S' (Z r)+2*inner ℝ (prodOp (fun _ => S (r1-r)) (Z r)) Z') r := by
  have d : ∀ a b : Fin j → J,HasDerivAt (fun t => ∏ h,S t (a h) (b h))
      (∑ h,(∏ h' ∈ univ.erase h,S (r1-r) (a h') (b h'))*S' (a h) (b h)) (r1-r) := by
    intro a b
    have := HasDerivAt.fun_finset_prod (u:=univ) (f:=fun h t => S t (a h) (b h)) (f':=fun h => S' (a h) (b h))
      (x:=(r1-r)) fun h _ => hS (a h) (b h)
    simpa only [smul_eq_mul] using this
  set dc := fun a b : Fin j → J => ∑ h,(∏ h' ∈ univ.erase h,S (r1-r) (a h') (b h'))*S' (a h) (b h)
  have hr : HasDerivAt (fun r => r1-r) (-1) r := by simpa using (hasDerivAt_id r).const_sub r1
  have dr : ∀ a b : Fin j → J,HasDerivAt (fun r => ∏ h,S (r1-r) (a h) (b h)) (dc a b*(-1)) r :=
    fun a b => by simpa only [Function.comp_def] using (d a b).comp r hr
  have D := HasDerivAt.fun_sum (u:=univ) fun a _ => HasDerivAt.fun_sum (u:=univ) fun b _ =>
    ((dr a b).mul (coord_deriv hZ b)).mul (coord_deriv hZ a)
  -- the weight part
  have fix : ∑ a,∑ b,dc a b*(Z r).ofLp b*(Z r).ofLp a=∑ h,wLeg (S (r1-r)) h S' (Z r) := by
    have h1 := HasDerivAt.fun_sum (u:=univ) fun a _ => HasDerivAt.fun_sum (u:=univ) fun b _ =>
      ((d a b).mul_const ((Z r).ofLp b)).mul_const ((Z r).ofLp a)
    have h2 := prodOp_deriv hS (Z r)
    have e : (fun t => inner ℝ (prodOp (fun _ => S t) (Z r)) (Z r))=
        fun t => ∑ a,∑ b,(∏ h,S t (a h) (b h))*(Z r).ofLp b*(Z r).ofLp a := by
      funext t; exact inner_coord _ _ _
    rw [e] at h2
    exact h1.unique h2
  have sym : inner ℝ (prodOp (fun _ => S (r1-r)) Z') (Z r)=inner ℝ (prodOp (fun _ => S (r1-r)) (Z r)) Z' := by
    rw [inner_prodOp,hsym,real_inner_comm]
  convert D using 1
  · funext r; exact inner_coord _ _ _
  · rw [← fix,two_mul]
    nth_rewrite 1 [← sym]
    rw [inner_coord,inner_coord,neg_eq_neg_one_mul,mul_sum]
    simp only [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [Pi.mul_apply]
    ring

end SlabHeat3D

namespace SlabHeat3D.FiniteMin
open Finset Set

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0) (P : ℕ)

/-- The pairing of the weighted level with its derivative splits into the generator and insertion
work, the last insertion, and the input (the source at level `0`, the rise from level `i-1`). -/
theorem wpair_split (W : ∀ i,E i →L[ℝ] E i) (r : ℝ) (i : ℕ) :
    2*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)=
      (2*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (A i (sumZ A Pc Rs b0 src P i r))+
        2*b0*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (Pc i (sumZ A Pc Rs b0 src P i r)))-
      2*b0*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (Pc i (recZ A Pc Rs b0 src i P r))+
      (match i with
        | 0 => 2*inner ℝ (W 0 (sumZ A Pc Rs b0 src P 0 r)) (src r)
        | k+1 => 2*inner ℝ (W (k+1) (sumZ A Pc Rs b0 src P (k+1) r)) (Rs k (sumZ A Pc Rs b0 src P k r))) := by
  rcases i with _|k
  · rw [sumD_zero]
    simp only [map_sub,inner_add_right,inner_sub_right,inner_smul_right]
    ring
  · rw [sumD_succ]
    simp only [map_sub,inner_add_right,inner_sub_right,inner_smul_right]
    ring

/-- **The energy inequality of pr:dir-energy at one time, summed over the levels.** If on each level
the weight derivative, the generator, the insertions and the rise into the next level give
`≤-ξj_iN_i+η` (the last level has no rise), the input costs `≤Cχ^2+η` and the last insertion
`≤η`, then `\sum_i(-w_i'+2⟨W_iZ_i,Z_i'⟩)≤-ξ\sum_ij_iN_i+Cχ^2+(2m+3)η`. -/
theorem dir_levels (W : ∀ i,E i →L[ℝ] E i) (w' jN : ℕ → ℝ) (r : ℝ) {ξ c η : ℝ} (m : ℕ)
    (hmain : ∀ i ≤ m,-w' i+(2*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (A i (sumZ A Pc Rs b0 src P i r))+
        2*b0*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (Pc i (sumZ A Pc Rs b0 src P i r)))+
        (ite (i < m) (2*inner ℝ (W (i+1) (sumZ A Pc Rs b0 src P (i+1) r)) (Rs i (sumZ A Pc Rs b0 src P i r))) 0) ≤
        -ξ*jN i+η)
    (hsrc : 2*inner ℝ (W 0 (sumZ A Pc Rs b0 src P 0 r)) (src r) ≤ c+η)
    (hlast : ∀ i ≤ m,|2*b0*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η) :
    ∑ i ∈ range (m+1),(-w' i+2*inner ℝ (W i (sumZ A Pc Rs b0 src P i r)) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)) ≤
      -ξ*∑ i ∈ range (m+1),jN i+c+(2*(m+1)+1)*η := by
  set Z := fun i => sumZ A Pc Rs b0 src P i r
  set base := fun i => -w' i+(2*inner ℝ (W i (Z i)) (A i (Z i))+2*b0*inner ℝ (W i (Z i)) (Pc i (Z i)))
  set last := fun i => 2*b0*inner ℝ (W i (Z i)) (Pc i (recZ A Pc Rs b0 src i P r))
  set rise := fun k => 2*inner ℝ (W (k+1) (Z (k+1))) (Rs k (Z k))
  have e : ∀ i,-w' i+2*inner ℝ (W i (Z i)) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)=
      base i-last i+(match i with | 0 => 2*inner ℝ (W 0 (Z 0)) (src r) | k+1 => rise k) := by
    intro i
    rw [wpair_split]
    rcases i with _|k <;> (simp only [base,last,rise,Z]; ring)
  simp only [Z] at e
  have hm : ∑ x ∈ range (m+1),(match x with
      | 0 => 2*inner ℝ (W 0 (sumZ A Pc Rs b0 src P 0 r)) (src r) | k+1 => rise k)=
      ∑ k ∈ range m,rise k+2*inner ℝ (W 0 (sumZ A Pc Rs b0 src P 0 r)) (src r) := by
    rw [sum_range_succ']
  rw [sum_congr rfl fun i _ => e i,sum_add_distrib,sum_sub_distrib,hm]
  have hb : ∑ i ∈ range (m+1),base i ≤ ∑ i ∈ range (m+1),(-ξ*jN i+η)-∑ k ∈ range m,rise k := by
    have h1 : ∑ i ∈ range (m+1),(ite (i < m) (rise i) 0)=∑ k ∈ range m,rise k := by
      rw [sum_range_succ,if_neg (lt_irrefl m),add_zero]
      exact sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
    have h2 : ∑ i ∈ range (m+1),(base i+(ite (i < m) (rise i) 0)) ≤ ∑ i ∈ range (m+1),(-ξ*jN i+η) :=
      sum_le_sum fun i hi => hmain i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [sum_add_distrib,h1] at h2
    linarith
  have hl : -∑ i ∈ range (m+1),last i ≤ (m+1)*η := by
    have : ∑ i ∈ range (m+1),-last i ≤ ∑ i ∈ range (m+1),η :=
      sum_le_sum fun i hi => (neg_le_abs _).trans (hlast i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    simp only [sum_neg_distrib,sum_const,card_range,nsmul_eq_mul] at this
    push_cast at this; linarith
  have hs : ∑ i ∈ range (m+1),(-ξ*jN i+η)=-ξ*∑ i ∈ range (m+1),jN i+(m+1)*η := by
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  rw [hs] at hb
  linarith

end SlabHeat3D.FiniteMin
