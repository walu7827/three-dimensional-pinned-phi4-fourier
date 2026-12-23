import SlabHeat3D.M4NearInv

/-!
# M4: the time derivative of the recursion falls on `χ` (le:gr-coarse)

growing.tex, le:gr-coarse: "Applying `𝖢_j` and dividing the recursion by `n` gives the
bound on `√n‖𝖢_jZ‖`, with the time derivative falling on `χ`". Here: uniqueness for
`Y'=AY+g`, `Y(0)=0` (`duh_unique`); a `C¹` forcing with `f(0)=0` has
`(duh A f)'=duh A f'` (`duh_hasDeriv_src`); so the derivative of the recursion is the
recursion with source `χ'S` (`recZ_hasDeriv`, `rec_slab_deriv`).
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exp_neg_mul (A : V →L[ℝ] V) (r : ℝ) :
    NormedSpace.exp (r • A)*NormedSpace.exp ((-r) • A)=1 := by
  have c1 : Commute (r • A) ((-r) • A) := ((Commute.refl A).smul_left r).smul_right (-r)
  have rad := NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1 (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))
    (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)),← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]

/-- **Uniqueness**: `Y'=AY+g`, `Y(0)=0` ⇒ `Y=duh A g`. -/
theorem duh_unique (A : V →L[ℝ] V) {Y g : ℝ → V} (hg : Continuous g)
    (hY : ∀ r,HasDerivAt Y (A (Y r)+g r) r) (h0 : Y 0=0) (r : ℝ) : Y r=duh A g r := by
  set D := fun r => Y r-duh A g r
  have hD : ∀ r,HasDerivAt D (A (D r)) r := fun r => by
    have := (hY r).sub (duh_deriv A hg r)
    convert this using 1
    simp only [D,map_sub]; abel
  have hE : ∀ s,HasDerivAt (fun s => NormedSpace.exp ((-s) • A) (D s)) 0 s := by
    intro s
    have c := (hasDerivAt_exp_smul_const (𝕂:=ℝ) A (-s)).scomp s (hasDerivAt_neg s)
    have e := c.clm_apply (hD s)
    convert e using 1
    simp only [Function.comp_def,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,neg_one_smul]
    have cm : NormedSpace.exp ((-s) • A)*A=A*NormedSpace.exp ((-s) • A) :=
      (((Commute.refl A).smul_left (-s)).exp_left).eq
    have cm' : NormedSpace.exp ((-s) • A) (A (D s))=A (NormedSpace.exp ((-s) • A) (D s)) := by
      have := congrArg (fun T : V →L[ℝ] V => T (D s)) cm; simpa using this
    simp only [← neg_smul,ContinuousLinearMap.neg_apply]
    rw [cm,ContinuousLinearMap.mul_apply,cm',neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) r 0
  simp only [neg_zero,zero_smul,NormedSpace.exp_zero,D,h0,duh_zero,sub_zero,
    ContinuousLinearMap.one_apply] at hc
  have : D r=0 := by
    have e1 : D r=(NormedSpace.exp (r • A)*NormedSpace.exp ((-r) • A)) (D r) := by rw [exp_neg_mul]; rfl
    rw [e1,ContinuousLinearMap.mul_apply,hc,map_zero]
  exact sub_eq_zero.1 this

/-- **A `C¹` forcing vanishing at `0`**: `(duh A f)'=duh A f'`. -/
theorem duh_hasDeriv_src (A : V →L[ℝ] V) {f f' : ℝ → V} (hf : ∀ r,HasDerivAt f (f' r) r)
    (hf' : Continuous f') (h0 : f 0=0) (r : ℝ) : HasDerivAt (duh A f) (duh A f' r) r := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have hW : ∀ r,HasDerivAt (fun r => A (duh A f r)+f r) (A (A (duh A f r)+f r)+f' r) r := fun r => by
    have := (A.hasFDerivAt.comp_hasDerivAt r (duh_deriv A hfc r)).add (hf r)
    convert this using 1
  have e := duh_unique A hf' hW (by simp [duh_zero,h0]) r
  rw [← e]
  exact duh_deriv A hfc r

theorem levelZ_hasDeriv (A Pc : V →L[ℝ] V) (b0 : ℝ) {g g' : ℕ → ℝ → V}
    (hg : ∀ l r,HasDerivAt (g l) (g' l r) r) (hg' : ∀ l,Continuous (g' l)) (h0 : ∀ l,g l 0=0) :
    ∀ l r,HasDerivAt (levelZ A Pc b0 g l) (levelZ A Pc b0 g' l r) r
  | 0,r => duh_hasDeriv_src A (hg 0) (hg' 0) (h0 0) r
  | l+1,r => by
    have hgc : ∀ l,Continuous (g l) := fun l => continuous_iff_continuousAt.2 fun r => (hg l r).continuousAt
    exact duh_hasDeriv_src A (f:=fun r => g (l+1) r+b0 • Pc (levelZ A Pc b0 g l r))
      (fun r => (hg (l+1) r).add ((Pc.hasFDerivAt.comp_hasDerivAt r (levelZ_hasDeriv A Pc b0 hg hg' h0 l r)).const_smul b0))
      ((hg' (l+1)).add ((Pc.continuous.comp (levelZ_cont A Pc b0 hg' l)).const_smul b0))
      (by simp [levelZ_zero,h0]) r

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]

/-- **The derivative of the recursion is the recursion with source `src'`.** -/
theorem recZ_hasDeriv (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src src' : ℝ → E 0}
    (hs : ∀ r,HasDerivAt src (src' r) r) (hs' : Continuous src') (h0 : src 0=0) :
    ∀ i l r,HasDerivAt (recZ A Pc Rs b0 src i l) (recZ A Pc Rs b0 src' i l r) r
  | 0,l,r => by
    refine levelZ_hasDeriv (A 0) (Pc 0) b0 (g:=fun l => if l=0 then src else 0)
      (g':=fun l => if l=0 then src' else 0) (fun l r => ?_) (fun l => ?_) (fun l => ?_) l r
    · beta_reduce; split_ifs
      · exact hs r
      · exact hasDerivAt_const r 0
    · beta_reduce; split_ifs
      · exact hs'
      · exact continuous_const
    · beta_reduce; split_ifs
      · exact h0
      · rfl
  | i+1,l,r => by
    exact levelZ_hasDeriv (A (i+1)) (Pc (i+1)) b0 (g:=fun l r => Rs i (recZ A Pc Rs b0 src i l r))
      (g':=fun l r => Rs i (recZ A Pc Rs b0 src' i l r))
      (fun l r => (Rs i).hasFDerivAt.comp_hasDerivAt r (recZ_hasDeriv A Pc Rs b0 hs hs' h0 i l r))
      (fun l => (Rs i).continuous.comp (recZ_cont A Pc Rs b0 hs' i l))
      (fun l => by simp [recZ_zero]) l r

end SlabHeat3D.FiniteMin

namespace SlabHeat3D
open FiniteMin Matrix Tensor

section slab
variable {n M : ℕ} [NeZero M]
variable (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (s : ℕ → ℝ) {ι : Type*} [Fintype ι]
    (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (S0 : Ten (SlabCoord (Site n M)) 4)

/-- **The derivative of `Z` is `Z` with source `χ'S`.** -/
theorem rec_slab_deriv {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (i l : ℕ) (r : ℝ) :
    HasDerivAt (recSlab U Ainv ε b0 H s a τ z χ S0 i l) (recSlab U Ainv ε b0 H s a τ z χ' S0 i l r) r := by
  unfold recSlab
  exact recZ_hasDeriv (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4)) _ _ _ _
    (src:=fun r => χ r • S0) (src':=fun r => χ' r • S0) (fun r => (hχ r).smul_const S0)
    (hχ'.smul continuous_const) (by simp [h0]) i l r

/-- **`n𝖢Z=Z'+sZ-(source)-b_0𝒫Z`**, bounded: the bound on `n‖𝖢_jZ‖` of le:gr-coarse. -/
theorem rec_slab_C_le {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    {r Xχ p : ℝ} (hX : |χ r| ≤ Xχ) (hb0 : 0 ≤ b0)
    (hP : ∀ i (v : Ten (SlabCoord (Site n M)) (2*i+4)),‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    {ρ : ℕ → ℝ} (hR : ∀ i (x : Ten (SlabCoord (Site n M)) (2*i+3+1)),‖riseL Ainv (2*i+3) x‖ ≤ ρ i*‖x‖)
    {B B' : ℕ → ℕ → ℝ} (hB : ∀ i l,‖recSlab U Ainv ε b0 H s a τ z χ S0 i l r‖ ≤ B i l)
    (hB' : ∀ i l,‖recSlab U Ainv ε b0 H s a τ z χ' S0 i l r‖ ≤ B' i l) (hρ : ∀ i,0 ≤ ρ i) (hp : 0 ≤ p)
    (i l : ℕ) :
    (n:ℝ)*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U Ainv ε b0 H s a τ z χ S0 i l r)‖ ≤
      B' i l+abs (s i)*B i l+(if i=0 then (if l=0 then Xχ*‖S0‖ else 0) else abs ((n:ℝ)*ε)*(ρ (i-1)*B (i-1) l))+
        (if l=0 then 0 else b0*(p*B i (l-1))) := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  set Z := recSlab U Ainv ε b0 H s a τ z χ S0
  set Z' := recSlab U Ainv ε b0 H s a τ z χ' S0
  set C := fun k => cSum (j:=2*k+4) (energyDriftMatrix U)ᵀ
  have nn : (n:ℝ)*‖C i (Z i l r)‖=‖(n:ℝ) • C i (Z i l r)‖ := by
    rw [norm_smul,Real.norm_natCast]
  have gen : ∀ w : Ten (SlabCoord (Site n M)) (2*i+4),Z' i l r=(n:ℝ) • C i (Z i l r)-s i • Z i l r+w →
      ‖(n:ℝ) • C i (Z i l r)‖ ≤ B' i l+abs (s i)*B i l+‖w‖ := by
    intro w e
    have : (n:ℝ) • C i (Z i l r)=Z' i l r+s i • Z i l r-w := by rw [e]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hB' i l) ?_)) le_rfl)
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB i l) (abs_nonneg _)
  rw [nn]
  cases i with
  | zero =>
    have h := rec_slab_first U Ainv ε b0 H s a τ z S0 hχc r
    cases l with
    | zero =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 0 0 r).unique h.1
      have hw : ‖χ r • S0‖ ≤ Xχ*‖S0‖ := by
        rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
      have := gen _ e
      simp only [if_true,add_zero]
      linarith
    | succ l =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 0 (l+1) r).unique (h.2 l)
      have hw : ‖b0 • grP U H a τ z 4 (Z 0 l r)‖ ≤ b0*(p*B 0 l) := by
        rw [norm_smul,Real.norm_of_nonneg hb0]
        exact mul_le_mul_of_nonneg_left ((hP 0 _).trans (mul_le_mul_of_nonneg_left (hB 0 l) hp)) hb0
      have := gen _ e
      simp only [if_true,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      linarith
  | succ i =>
    have h := rec_slab_next U Ainv ε b0 H s a τ z S0 hχc i r
    have hr : ∀ l,‖((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i l r)‖ ≤ abs ((n:ℝ)*ε)*(ρ i*B i l) := fun l => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hR i _).trans (mul_le_mul_of_nonneg_left (hB i l) (hρ i))) (abs_nonneg _)
    cases l with
    | zero =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 (i+1) 0 r).unique h.1
      have := gen _ e
      have hw := hr 0
      simp only [Nat.add_one_ne_zero,if_false,if_true,add_zero,Nat.add_sub_cancel]
      linarith
    | succ l =>
      have e := (rec_slab_deriv U Ainv ε b0 H s a τ z S0 hχ hχ' h0 (i+1) (l+1) r).unique (h.2 l)
      have e' : Z' (i+1) (l+1) r=(n:ℝ) • C (i+1) (Z (i+1) (l+1) r)-s (i+1) • Z (i+1) (l+1) r+
          (((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i (l+1) r)+b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l r)) :=
        e.trans (by abel)
      have := gen _ e'
      have hw : ‖((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i (l+1) r)+b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l r)‖ ≤
          abs ((n:ℝ)*ε)*(ρ i*B i (l+1))+b0*(p*B (i+1) l) := by
        refine (norm_add_le _ _).trans (add_le_add (hr (l+1)) ?_)
        rw [norm_smul,Real.norm_of_nonneg hb0]
        exact mul_le_mul_of_nonneg_left ((hP (i+1) _).trans (mul_le_mul_of_nonneg_left (hB (i+1) l) hp)) hb0
      simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      linarith

end slab
end SlabHeat3D
