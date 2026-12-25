import SlabHeat3D.M4QRead
import SlabHeat3D.M4RecF

/-!
# M4: the size of the cut reading

growing.tex, proof of le:gr-identities: "Below `U_*`, a term with `l'≥1` insertions in the
current interval gains `U_*/n`". The source of `Z_{i,l}` is bounded pointwise by the norms of
the previous levels (`recSrc_le`: the rise by `raiseCost`, the insertion by its operator bound),
so the window part of the cut reading is at most `T` times that bound (`window_src_le`), and the
reading input of `diag_q` becomes `A·brk(nT)+physRowConst·T·S` (`rec_read193_size`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The pointwise bound of the source of the level `(i,l)`. -/
def srcB (n : ℕ) (ν ε b0 p Xχ S0n : ℝ) (X : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  (if i=0 then (if l=0 then Xχ*S0n else 0) else
    |(n:ℝ)*ε| *(raiseCost ν (2*(i-1)+3)*X (i-1) l))+(if l=0 then 0 else |b0| *(p*X i (l-1)))

/-- **The source is bounded by the previous levels.** -/
theorem recSrc_le (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → (ℤ × ℤ))
    (χ : ℝ → ℝ) (S0 : Ten (SlabCoord (Site n M)) 4) {p Xχ : ℝ} (hp : 0 ≤ p) (X : ℕ → ℕ → ℝ) (u : ℝ)
    (hP : ∀ j (v : Ten (SlabCoord (Site n M)) j),‖grP U H a τ z j v‖ ≤ p*‖v‖) (hχ : |χ u| ≤ Xχ)
    (hX : ∀ i l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l) (i l : ℕ) :
    ‖recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l u‖ ≤ srcB n ν ε b0 p Xχ ‖S0‖ X i l := by
  have rc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  have ins : ∀ j (v : Ten (SlabCoord (Site n M)) j) (Y : ℝ),‖v‖ ≤ Y →
      ‖b0 • grP U H a τ z j v‖ ≤ |b0| *(p*Y) := fun j v Y hv => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hP j v).trans (mul_le_mul_of_nonneg_left hv hp)) (abs_nonneg _)
  have rise : ∀ i' l',‖(((n:ℝ)*ε) • riseL U⁻¹ (2*i'+3)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u)‖ ≤
      |(n:ℝ)*ε| *(raiseCost ν (2*i'+3)*X i' l') := fun i' l' => by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((riseL_le hν hε hs _ _).trans
      (mul_le_mul_of_nonneg_left (hX i' l') (rc _))) (abs_nonneg _)
  match i,l with
  | 0,0 =>
    simp only [recSrc,srcB,if_true]
    rw [norm_smul,Real.norm_eq_abs,add_zero]
    exact mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
  | 0,l+1 =>
    simp only [recSrc,srcB,if_true,Nat.add_one_ne_zero,if_false,zero_add,Nat.add_sub_cancel]
    exact ins _ _ _ (hX 0 l)
  | i+1,0 =>
    simp only [recSrc,srcB,if_true,Nat.add_one_ne_zero,if_false,add_zero,Nat.add_sub_cancel]
    exact rise i 0
  | i+1,l+1 =>
    simp only [recSrc,srcB,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    exact (norm_add_le _ _).trans (add_le_add (rise i (l+1)) (ins _ _ _ (hX (i+1) l)))

/-- **The window part of the cut reading**: `T` times the source bound. -/
theorem window_src_le (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → (ℤ × ℤ))
    {χ : ℝ → ℝ} (hχc : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) {p Xχ : ℝ} (hp : 0 ≤ p)
    (X : ℕ → ℕ → ℝ) {r T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ j (v : Ten (SlabCoord (Site n M)) j),‖grP U H a τ z j v‖ ≤ p*‖v‖)
    (hχ : ∀ u ∈ Icc (r-T) r,|χ u| ≤ Xχ)
    (hX : ∀ u ∈ Icc (r-T) r,∀ i l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l) (i l : ℕ) :
    ∫ u in (r-T)..r,‖recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l u‖ ≤
      T*srcB n ν ε b0 p Xχ ‖S0‖ X i l := by
  have hle : r-T ≤ r := by linarith
  have := intervalIntegral.integral_mono_on hle
    ((recSrc_cont hν hε hs b0 H sc a τ z χ S0 hχc i l).norm.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    (continuous_const.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    (fun u hu => recSrc_le hν hε hs b0 H sc a τ z χ S0 hp X u hP (hχ u hu) (hX u hu) i l)
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at this
  exact this

/-- **The reading input of `diag_q` for `Z_{i,l}(r)`, sized**: with le:twoleg at `r-T` up to
the time `nT`, every reading is at most `A·brk(nT)+physRowConst·T·S_{i,l}`, `S_{i,l}` the source
bound on the window. -/
theorem rec_read193_size (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → (ℤ × ℤ)) {χ : ℝ → ℝ} (hχc : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    (hS : ∀ p,permL p S0=S0) (i l : ℕ) (hsc : 0 ≤ sc i) {p Xχ : ℝ} (hp : 0 ≤ p) (X : ℕ → ℕ → ℝ)
    {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (hP : ∀ j (v : Ten (SlabCoord (Site n M)) j),‖grP U H a τ z j v‖ ≤ p*‖v‖)
    (hχ : ∀ u ∈ Icc (r-T) r,|χ u| ≤ Xχ)
    (hX : ∀ u ∈ Icc (r-T) r,∀ i l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l)
    (htw : TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l (r-T)) Th A)
    {d' : ℕ} (e : MarkLayout (2*i+3+1) d') (u v : Equiv.Perm I) (ic c : Bool) :
    cLength (EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r)).val) ≤
      A*brk n (n*T)+physRowConst ν*(T*srcB n ν ε b0 p Xχ ‖S0‖ X i l) :=
  (rec_read193 hν hε hs hn b0 H sc a τ z hχc S0 hS i l hsc hT hTh htw e u v ic c).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (window_src_le hν hε hs b0 H sc a τ z hχc S0 hp X hT hP hχ hX i l) (physRowConst_nonneg ν)))

end
end SlabHeat3D
