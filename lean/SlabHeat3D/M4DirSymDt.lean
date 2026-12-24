import SlabHeat3D.M4DirBoundU

/-!
# M4: the time derivative of the realization of a symbol

directional.tex, le:dir-transport: "Differentiate the realization with `B_1`"; the weight `S(t)` of
eq:dir-S is differentiated in `t` on each time piece. Away from the corner `T_1` the position factors are
smooth near the slice, so `∂_t∂_xc=∂_x∂_tc` (symmetry of the second derivative), and the entries of the
realization `A_b(t)` have the derivative `symAt` (the realization of `∂_tb`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

/-- **Mixed partials on an open set**: if `c` is smooth on an open `O` containing the line `{t}×ℝ` and
`g=∂_tc` on `O`, then `∂_t(∂_xc)(t,x)=∂_xg(t,x)`. -/
theorem mixed_open {O : Set (ℝ × ℝ)} (hO : IsOpen O) {c g : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c O)
    (hg : ∀ q ∈ O,g q=fderiv ℝ c q (1,0)) {t x : ℝ} (hline : ∀ x',((t,x') : ℝ × ℝ) ∈ O) :
    HasDerivAt (fun t' => cX c t' x) (cX g t x) t := by
  have hca : ∀ q ∈ O,ContDiffAt ℝ ∞ c q := fun q hq => hc.contDiffAt (hO.mem_nhds hq)
  have hfd : ∀ q ∈ O,HasFDerivAt c (fderiv ℝ c q) q :=
    fun q hq => ((hca q hq).differentiableAt (by simp)).hasFDerivAt
  have hfd2 : ∀ q ∈ O,HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) q) q := fun q hq =>
    (((hca q hq).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  -- the slice derivatives
  have sl : ∀ t' x',((t',x') : ℝ × ℝ) ∈ O → cX c t' x'=fderiv ℝ c (t',x') (0,1) := by
    intro t' x' h
    have hl : HasDerivAt (fun x : ℝ => ((t',x) : ℝ × ℝ)) (0,1) x' := (hasDerivAt_const x' t').prodMk (hasDerivAt_id x')
    exact ((hfd _ h).comp_hasDerivAt x' hl).deriv
  -- `∂_t` of `fderiv c (·,x) (0,1)`
  have ht : HasDerivAt (fun t' => fderiv ℝ c (t',x) (0,1)) (fderiv ℝ (fderiv ℝ c) (t,x) (1,0) (0,1)) t := by
    have hl : HasDerivAt (fun t' : ℝ => ((t',x) : ℝ × ℝ)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h1 := (hfd2 _ (hline x)).comp_hasDerivAt t hl
    have ev : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
        (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)) (fderiv ℝ c (t,x)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).hasFDerivAt
    exact ev.comp_hasDerivAt t h1
  have evt : (fun t' => cX c t' x) =ᶠ[𝓝 t] fun t' => fderiv ℝ c (t',x) (0,1) := by
    have hc' : Continuous fun t' : ℝ => ((t',x) : ℝ × ℝ) := continuous_id.prodMk continuous_const
    have := (hO.preimage hc').mem_nhds (show t ∈ (fun t' : ℝ => ((t',x) : ℝ × ℝ)) ⁻¹' O from hline x)
    exact Filter.mem_of_superset this fun t' h => sl t' x h
  -- `∂_x` of `g(t,·)=fderiv c (t,·) (1,0)`
  have hx : HasDerivAt (fun x' => g (t,x')) (fderiv ℝ (fderiv ℝ c) (t,x) (0,1) (1,0)) x := by
    have hl : HasDerivAt (fun x' : ℝ => ((t,x') : ℝ × ℝ)) (0,1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have h1 := (hfd2 _ (hline x)).comp_hasDerivAt x hl
    have ev : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
        (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)) (fderiv ℝ c (t,x)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).hasFDerivAt
    have h2 := ev.comp_hasDerivAt x h1
    have e : (fun x' => g (t,x'))=fun x' => fderiv ℝ c (t,x') (1,0) := funext fun x' => hg _ (hline x')
    rw [e]; exact h2
  have sym := ((hca _ (hline x)).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; first | exact WithTop.coe_le_coe.mpr le_top | exact ENat.LEInfty.out | decide | norm_num))
    ((1,0) : ℝ × ℝ) ((0,1) : ℝ × ℝ)
  have e : cX g t x=fderiv ℝ (fderiv ℝ c) (t,x) (1,0) (0,1) := by
    rw [sym]; exact hx.deriv
  rw [e]
  exact ht.congr_of_eventuallyEq evt

/-- **Away from the corner, `∂_t∂_xc=∂_x∂_tc`.** -/
theorem cX_tderiv {T1 : ℝ} {c : ℝ × ℝ → ℝ} (hc : PieceSmooth T1 c) {t : ℝ} (ht : t ≠ T1) (x : ℝ) :
    HasDerivAt (fun t' => cX c t' x) (cX (cT T1 c) t x) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · have hO : IsOpen {q : ℝ × ℝ | q.1<T1} := isOpen_lt continuous_fst continuous_const
    refine mixed_open hO (hc.2.1.mono fun q hq => le_of_lt (show q.1<T1 from hq)) (fun q hq => ?_)
      (fun x' => show ((t,x') : ℝ × ℝ).1<T1 from h)
    have hq' : q.1 ≤ T1 := le_of_lt (show q.1<T1 from hq)
    have hn : {q : ℝ × ℝ | q.1 ≤ T1} ∈ 𝓝 q :=
      Filter.mem_of_superset (hO.mem_nhds hq) fun q hq => le_of_lt (show q.1<T1 from hq)
    simp only [cT,twoPiece,hq',if_true,pdW]
    rw [fderivWithin_of_mem_nhds hn]
  · have hO : IsOpen {q : ℝ × ℝ | T1<q.1} := isOpen_lt continuous_const continuous_fst
    refine mixed_open hO (hc.2.2.mono fun q hq => le_of_lt (show T1<q.1 from hq)) (fun q hq => ?_)
      (fun x' => show T1<((t,x') : ℝ × ℝ).1 from h)
    have hq' : ¬ q.1 ≤ T1 := not_le.mpr (show T1<q.1 from hq)
    have hn : {q : ℝ × ℝ | T1 ≤ q.1} ∈ 𝓝 q :=
      Filter.mem_of_superset (hO.mem_nhds hq) fun q hq => le_of_lt (show T1<q.1 from hq)
    simp only [cT,twoPiece,hq',if_false,pdW]
    rw [fderivWithin_of_mem_nhds hn]

/-! ### Entrywise derivatives of matrices -/

/-- Entrywise derivative of a matrix-valued function. -/
def EDeriv {X Y : Type*} (F : ℝ → Matrix X Y ℝ) (F' : Matrix X Y ℝ) (t : ℝ) : Prop :=
  ∀ i j,HasDerivAt (fun t => F t i j) (F' i j) t

section ed
variable {X Y Z : Type*} [Fintype X] [Fintype Y] {t : ℝ}

theorem ed_const (A : Matrix X Y ℝ) : EDeriv (fun _ => A) 0 t := fun i j => hasDerivAt_const t (A i j)

theorem ed_mul_left (A : Matrix Z X ℝ) {F : ℝ → Matrix X Y ℝ} {F'} (h : EDeriv F F' t) :
    EDeriv (fun t => A*F t) (A*F') t := fun i j => by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (h k j).const_mul (A i k)

theorem ed_mul_right (A : Matrix Y Z ℝ) {F : ℝ → Matrix X Y ℝ} {F'} (h : EDeriv F F' t) :
    EDeriv (fun t => F t*A) (F'*A) t := fun i j => by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (h i k).mul_const (A k j)

theorem ed_add {F G : ℝ → Matrix X Y ℝ} {F' G'} (hF : EDeriv F F' t) (hG : EDeriv G G' t) :
    EDeriv (fun t => F t+G t) (F'+G') t := fun i j => (hF i j).add (hG i j)

theorem ed_sub {F G : ℝ → Matrix X Y ℝ} {F' G'} (hF : EDeriv F F' t) (hG : EDeriv G G' t) :
    EDeriv (fun t => F t-G t) (F'-G') t := fun i j => (hF i j).sub (hG i j)

theorem ed_smul (c : ℝ) {F : ℝ → Matrix X Y ℝ} {F'} (hF : EDeriv F F' t) :
    EDeriv (fun t => c • F t) (c • F') t := fun i j => (hF i j).const_mul c

theorem ed_neg {F : ℝ → Matrix X Y ℝ} {F'} (hF : EDeriv F F' t) :
    EDeriv (fun t => -F t) (-F') t := fun i j => (hF i j).neg

theorem ed_transpose {F : ℝ → Matrix X Y ℝ} {F'} (hF : EDeriv F F' t) :
    EDeriv (fun t => (F t)ᵀ) F'ᵀ t := fun i j => hF j i

theorem ed_sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → Matrix X Y ℝ} {F' : ι → Matrix X Y ℝ}
    (h : ∀ i ∈ S,EDeriv (F i) (F' i) t) : EDeriv (fun t => ∑ i ∈ S,F i t) (∑ i ∈ S,F' i) t := fun a b => by
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun i hi => h i hi a b

theorem ed_blocks {X' Y' : Type*} {A : ℝ → Matrix X Y ℝ} {B : ℝ → Matrix X Y' ℝ} {C : ℝ → Matrix X' Y ℝ}
    {D : ℝ → Matrix X' Y' ℝ} {A' B' C' D'} (hA : EDeriv A A' t) (hB : EDeriv B B' t) (hC : EDeriv C C' t)
    (hD : EDeriv D D' t) : EDeriv (fun t => fromBlocks (A t) (B t) (C t) (D t)) (fromBlocks A' B' C' D') t := by
  rintro (i|i) (j|j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

end ed

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem ed_realMat (U : Matrix I I ℝ) {E O : ℝ → Matrix I I ℝ} {E' O'} {t : ℝ} (hE : EDeriv E E' t)
    (hO : EDeriv O O' t) : EDeriv (fun t => realMat U (E t) (O t)) (realMat U E' O') t := by
  unfold realMat
  exact ed_blocks (ed_mul_right U (ed_mul_left U hE)) (ed_mul_left U hO) (ed_neg (ed_mul_right U hO))
    (ed_smul _ (ed_add (ed_mul_left (U*U) hE) (ed_mul_right (U*U) hE)))

theorem ed_physM {E O : ℝ → Matrix I I ℝ} {E' O'} {t : ℝ} (hE : EDeriv E E' t) (hO : EDeriv O O' t) :
    EDeriv (fun t => physM (E t) (O t)) (physM E' O') t := by
  unfold physM
  have z := ed_const (X:=I) (Y:=I) (t:=t) 0
  exact ed_blocks z (ed_smul _ hE) (ed_smul _ (ed_transpose hE)) (ed_neg (ed_smul _ (ed_add hO (ed_transpose hO))))

theorem ed_midK {c : ℝ × ℝ → ℝ} {c' : ℝ → ℝ} {t : ℝ} (h : ∀ x,HasDerivAt (fun t => c (t,x)) (c' x) t)
    (f : ℤ → Face M → ℝ) : EDeriv (fun t => midK n (fun x => c (t,x)) f) (midK n c' f) t := fun l l' => by
  simp only [midK]
  exact (h _).mul_const _

theorem ed_midK_cX {c g : ℝ × ℝ → ℝ} {t : ℝ} (h : ∀ x,HasDerivAt (fun t => cX c t x) (cX g t x) t)
    (f : ℤ → Face M → ℝ) : EDeriv (fun t => midK n (fun y => 1*clampF (cX c t) y) f)
      (midK n (fun y => 1*clampF (cX g t) y) f) t := by
  have mem : ∀ x ∈ Icc (0:ℝ) 1,x ∈ Icc (-1:ℝ) 2 := fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have e : ∀ s,midK n (fun y => 1*clampF (cX c s) y) f=midK n (fun y => cX c s y) f := fun s =>
    midK_congr (fun x hx => by rw [one_mul,clampF_eq _ (mem x hx)]) f
  have e' : midK n (fun y => 1*clampF (cX g t) y) f=midK n (fun y => cX g t y) f :=
    midK_congr (fun x hx => by rw [one_mul,clampF_eq _ (mem x hx)]) f
  simp only [e,e']
  exact ed_midK (c:=fun q => cX c q.1 q.2) h f

theorem ed_hcorr (ν : ℝ) {c d : ℝ × ℝ → ℝ} {gc gd : ℝ × ℝ → ℝ} {t : ℝ}
    (hc : ∀ x,HasDerivAt (fun t => cX c t x) (cX gc t x) t) (hd : ∀ x,HasDerivAt (fun t => cX d t x) (cX gd t x) t)
    (fE fO : ℤ → Face M → ℝ) :
    EDeriv (fun t => hcorr (n:=n) ν (cX c t) (cX d t) fE fO) (hcorr ν (cX gc t) (cX gd t) fE fO) t := by
  unfold hcorr
  have p := ed_physM (ed_midK_cX (n:=n) hc (ndiff fE)) (ed_midK_cX (n:=n) hd (ndiff fO))
  have q := ed_mul_right (Dm (n:=n) (M:=M) ν) (ed_mul_left (Dm (n:=n) (M:=M) ν) p)
  exact ed_smul _ (ed_mul_right _ (ed_sub (ed_mul_right rotS q) (ed_mul_left rotS q)))

variable {ι : Type}

/-- **The time derivative of the realization**: away from the corner, the entries of `A_b(t)` have the
derivative `symAt`, the realization of `∂_tb` with its correction. -/
theorem symA_deriv {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) (fE fO : ι → ℤ → Face M → ℝ) {t : ℝ} (ht : t ≠ T1) :
    EDeriv (symA U ν S c d fE fO) (symAt U ν T1 S c d fE fO t) t := by
  unfold symA symAt
  refine ed_sum S fun i _ => ed_add (ed_realMat U (ed_midK (fun x => cT_deriv (hc i).1 ht x) _)
    (ed_midK (fun x => cT_deriv (hc i).2 ht x) _)) (ed_smul _ ?_)
  exact ed_hcorr ν (fun x => cX_tderiv (hc i).1 ht x) (fun x => cX_tderiv (hc i).2 ht x) _ _

end
end SlabHeat3D
