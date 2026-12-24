import SlabHeat3D.M4DirZero
import SlabHeat3D.M4Symbol

/-!
# M4: the position factors of a symbol on the slab

directional.tex, eq:dir-symbol: the position factors `c(t,x)` are smooth on each closed time piece
(`PieceSmooth`). On the slab the midpoint kernels and the multipliers only sample `x∈[0,1]`; the
estimates of the realization use global bounds and a global Lipschitz constant of `x↦c(t,x)` and of
its first `x`-derivative. Here: the `x`-slice derivatives of a piecewise smooth function, their
bounds uniform in `t∈[0,T_0]`, `x∈[-1,2]`, and the cut `clampF` (equal to the function on `[-1,2]`).
-/

namespace SlabHeat3D
open Set Filter Topology EulerSum
open scoped ContDiff

noncomputable section

/-! ### Partial derivatives within a closed piece -/

/-- The derivative within `S` in the direction `v`. -/
def pdW (S : Set (ℝ × ℝ)) (c : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (q : ℝ × ℝ) : ℝ := fderivWithin ℝ c S q v

theorem pdW_smooth {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {c : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c S)
    (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (pdW S c v) S := by
  have h := hc.fderivWithin hS (m:=∞) (by simp)
  exact h.clm_apply contDiffOn_const

/-- Along a line of `S` in the direction `(0,1)`, `pdW` is the slice derivative. -/
theorem pdW_slice {S : Set (ℝ × ℝ)} {c : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c S) {t : ℝ} (hline : ∀ x,(t,x) ∈ S)
    (x : ℝ) : HasDerivAt (fun x => c (t,x)) (pdW S c (0,1) (t,x)) x := by
  have h1 : HasFDerivWithinAt c (fderivWithin ℝ c S (t,x)) S (t,x) :=
    ((hc.differentiableOn (by simp)) _ (hline x)).hasFDerivWithinAt
  have h2 : HasDerivAt (fun x : ℝ => ((t,x) : ℝ × ℝ)) (0,1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have h3 := h1.comp_hasDerivWithinAt x h2.hasDerivWithinAt (s:=univ) (fun y _ => hline y)
  rw [hasDerivWithinAt_univ] at h3
  exact h3

theorem half_le_unique (T1 : ℝ) : UniqueDiffOn ℝ {q : ℝ × ℝ | q.1 ≤ T1} := by
  refine uniqueDiffOn_convex ?_ ⟨(T1-1,0),?_⟩
  · exact convex_halfSpace_le (f:=fun q : ℝ × ℝ => q.1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ T1
  · have : {q : ℝ × ℝ | q.1<T1} ⊆ {q : ℝ × ℝ | q.1 ≤ T1} := fun q h => (le_of_lt (show q.1<T1 from h) : q.1 ≤ T1)
    refine interior_mono this ?_
    rw [(isOpen_lt continuous_fst continuous_const).interior_eq]; simp

theorem half_ge_unique (T1 : ℝ) : UniqueDiffOn ℝ {q : ℝ × ℝ | T1 ≤ q.1} := by
  refine uniqueDiffOn_convex ?_ ⟨(T1+1,0),?_⟩
  · exact convex_halfSpace_ge (f:=fun q : ℝ × ℝ => q.1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ T1
  · have : {q : ℝ × ℝ | T1<q.1} ⊆ {q : ℝ × ℝ | T1 ≤ q.1} := fun q h => (le_of_lt (show T1<q.1 from h) : T1 ≤ q.1)
    refine interior_mono this ?_
    rw [(isOpen_lt continuous_const continuous_fst).interior_eq]; simp

/-! ### Slice derivatives -/

/-- `∂_xc(t,x)`. -/
def cX (c : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun x => c (t,x)) x

/-- `∂_x^2c(t,x)`. -/
def cXX (c : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun x => cX c t x) x

/-- On a piece, the slice derivatives are the piece derivatives, and exist. -/
theorem slice_piece {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {c : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c S)
    {t : ℝ} (hline : ∀ x,(t,x) ∈ S) (x : ℝ) :
    HasDerivAt (fun x => c (t,x)) (cX c t x) x ∧ HasDerivAt (fun x => cX c t x) (cXX c t x) x ∧
      cX c t x=pdW S c (0,1) (t,x) ∧ cXX c t x=pdW S (pdW S c (0,1)) (0,1) (t,x) := by
  have d1 : ∀ x,HasDerivAt (fun x => c (t,x)) (pdW S c (0,1) (t,x)) x := pdW_slice hc hline
  have e1 : ∀ x,cX c t x=pdW S c (0,1) (t,x) := fun x => (d1 x).deriv
  have d2 : ∀ x,HasDerivAt (fun x => cX c t x) (pdW S (pdW S c (0,1)) (0,1) (t,x)) x := by
    intro x
    have h := pdW_slice (pdW_smooth hS hc (0,1)) hline x
    have ee : (fun x => cX c t x)=fun x => pdW S c (0,1) (t,x) := funext e1
    rw [ee]; exact h
  have e2 : cXX c t x=pdW S (pdW S c (0,1)) (0,1) (t,x) := (d2 x).deriv
  refine ⟨?_,?_,e1 x,e2⟩
  · rw [e1]; exact d1 x
  · rw [e2]; exact d2 x

/-- **Slice derivatives of a piecewise smooth function**: they exist everywhere, and on
`[0,T_0]×[-1,2]` the function and its first two `x`-derivatives are bounded. -/
theorem piece_slice {T1 : ℝ} {c : ℝ × ℝ → ℝ} (hc : PieceSmooth T1 c) (T0 : ℝ) :
    (∀ t x,HasDerivAt (fun x => c (t,x)) (cX c t x) x ∧ HasDerivAt (fun x => cX c t x) (cXX c t x) x) ∧
    ∃ C,0 ≤ C ∧ ∀ t ∈ Icc 0 T0,∀ x ∈ Icc (-1:ℝ) 2,|c (t,x)| ≤ C ∧ |cX c t x| ≤ C ∧ |cXX c t x| ≤ C := by
  set S1 := {q : ℝ × ℝ | q.1 ≤ T1}
  set S2 := {q : ℝ × ℝ | T1 ≤ q.1}
  have u1 := half_le_unique T1
  have u2 := half_ge_unique T1
  have K : IsCompact (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  refine ⟨fun t x => ?_,?_⟩
  · rcases le_total t T1 with h|h
    · obtain ⟨a,b,-,-⟩ := slice_piece u1 hc.2.1 (t:=t) (fun x => h) x; exact ⟨a,b⟩
    · obtain ⟨a,b,-,-⟩ := slice_piece u2 hc.2.2 (t:=t) (fun x => h) x; exact ⟨a,b⟩
  -- bounds of a function continuous on a piece, on the compact part of it
  have bd : ∀ {S : Set (ℝ × ℝ)} (g : ℝ × ℝ → ℝ),ContinuousOn g S → IsClosed S →
      ∃ C,0 ≤ C ∧ ∀ q ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S,|g q| ≤ C := by
    intro S g hg hcl
    obtain ⟨C,hC⟩ := (K.inter_right hcl).exists_bound_of_continuousOn
      (hg.mono inter_subset_right)
    exact ⟨max C 0,le_max_right _ _,fun q hq => ((hC q hq).trans (le_max_left _ _))⟩
  have cl1 : IsClosed S1 := isClosed_le continuous_fst continuous_const
  have cl2 : IsClosed S2 := isClosed_le continuous_const continuous_fst
  obtain ⟨A0,a0,hA0⟩ := bd c hc.1.continuousOn cl1
  obtain ⟨A1,a1,hA1⟩ := bd (pdW S1 c (0,1)) (pdW_smooth u1 hc.2.1 _).continuousOn cl1
  obtain ⟨A2,a2,hA2⟩ := bd (pdW S1 (pdW S1 c (0,1)) (0,1)) (pdW_smooth u1 (pdW_smooth u1 hc.2.1 _) _).continuousOn cl1
  obtain ⟨B1,b1,hB1⟩ := bd (pdW S2 c (0,1)) (pdW_smooth u2 hc.2.2 _).continuousOn cl2
  obtain ⟨B2,b2,hB2⟩ := bd (pdW S2 (pdW S2 c (0,1)) (0,1)) (pdW_smooth u2 (pdW_smooth u2 hc.2.2 _) _).continuousOn cl2
  obtain ⟨A0',a0',hA0'⟩ := bd c hc.1.continuousOn cl2
  refine ⟨A0+A0'+A1+A2+B1+B2,by positivity,fun t ht x hx => ?_⟩
  have hq : ((t,x) : ℝ × ℝ) ∈ Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2 := ⟨ht,hx⟩
  rcases le_total t T1 with h|h
  · obtain ⟨-,-,e1,e2⟩ := slice_piece u1 hc.2.1 (t:=t) (fun x => h) x
    have m : ((t,x) : ℝ × ℝ) ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S1 := ⟨hq,h⟩
    rw [e1,e2]
    exact ⟨(hA0 _ m).trans (by linarith),(hA1 _ m).trans (by linarith),(hA2 _ m).trans (by linarith)⟩
  · obtain ⟨-,-,e1,e2⟩ := slice_piece u2 hc.2.2 (t:=t) (fun x => h) x
    have m : ((t,x) : ℝ × ℝ) ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S2 := ⟨hq,h⟩
    rw [e1,e2]
    exact ⟨(hA0' _ m).trans (by linarith),(hB1 _ m).trans (by linarith),(hB2 _ m).trans (by linarith)⟩

/-! ### The cut to `[-1,2]` -/

/-- `g` frozen outside `[-1,2]`. -/
def clampF (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max (-1) (min 2 x))

theorem clamp_mem (x : ℝ) : max (-1) (min 2 x) ∈ Icc (-1:ℝ) 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clampF_eq (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) : clampF g x=g x := by
  unfold clampF; rw [min_eq_right hx.2,max_eq_right hx.1]

theorem clampF_bd {g : ℝ → ℝ} {C : ℝ} (h : ∀ x ∈ Icc (-1:ℝ) 2,|g x| ≤ C) (x : ℝ) : |clampF g x| ≤ C :=
  h _ (clamp_mem x)

theorem clampF_lip {g g' : ℝ → ℝ} (hd : ∀ x,HasDerivAt g (g' x) x) {L : ℝ}
    (hL : ∀ x ∈ Icc (-1:ℝ) 2,|g' x| ≤ L) (x y : ℝ) : |clampF g x-clampF g y| ≤ L*|x-y| := by
  have mv : ∀ u ∈ Icc (-1:ℝ) 2,∀ v ∈ Icc (-1:ℝ) 2,|g u-g v| ≤ L*|u-v| := by
    intro u hu v hv
    have h := (convex_Icc (-1:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=g) (f':=g') (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => by simpa using hL z hz) hv hu
    simpa [Real.norm_eq_abs] using h
  have hcl : |max (-1) (min 2 x)-max (-1) (min 2 y)| ≤ |x-y| := by
    have a := abs_max_sub_max_le_max (-1:ℝ) (min 2 x) (-1) (min 2 y)
    have b := abs_min_sub_min_le_max (2:ℝ) x 2 y
    simp only [sub_self,abs_zero] at a b
    refine a.trans (max_le (abs_nonneg _) (b.trans (max_le (abs_nonneg _) le_rfl)))
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (by norm_num))
  exact (mv _ (clamp_mem x) _ (clamp_mem y)).trans (mul_le_mul_of_nonneg_left hcl L0)

theorem clampF_deriv {g g' : ℝ → ℝ} {x : ℝ} (hd : HasDerivAt g (g' x) x) (hx : x ∈ Ioo (-1:ℝ) 2) :
    HasDerivAt (clampF g) (g' x) x := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact clampF_eq g ⟨hz.1.le,hz.2.le⟩

end
end SlabHeat3D
