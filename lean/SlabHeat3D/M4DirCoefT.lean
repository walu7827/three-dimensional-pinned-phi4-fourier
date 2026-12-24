import SlabHeat3D.M4DirTermStep

/-!
# M4: time derivatives of the position factors of a symbol

directional.tex, le:dir-transport (`∂_tS`) and le:dir-strict ("piecewise smooth and continuous in `t`",
derivatives for `0<t<T_0`, `t≠T_1`): for a factor `c` smooth on each closed piece `t≤T_1`, `t≥T_1`,
`∂_tc` is taken on the piece; away from the corner it is the derivative in `t`, its `x`-slices have
two derivatives, and on `[0,T_0]×[-1,2]` all are bounded.
-/

namespace SlabHeat3D
open Set EulerSum
open scoped ContDiff

noncomputable section

/-- A function given by `g_1` on `t≤T_1` and by `g_2` after. -/
def twoPiece (T1 : ℝ) (g1 g2 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := if q.1 ≤ T1 then g1 q else g2 q

/-- **Slices of a two-piece function**: if each piece is smooth on its closed half-plane, the
`x`-slices have two derivatives everywhere and on `[0,T_0]×[-1,2]` all three are bounded. -/
theorem twoPiece_slice {T1 : ℝ} {g1 g2 : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ g1 {q | q.1 ≤ T1})
    (h2 : ContDiffOn ℝ ∞ g2 {q | T1 ≤ q.1}) (T0 : ℝ) :
    let G := twoPiece T1 g1 g2
    (∀ t x,HasDerivAt (fun x => G (t,x)) (cX G t x) x ∧ HasDerivAt (fun x => cX G t x) (cXX G t x) x) ∧
    ∃ C,0 ≤ C ∧ ∀ t ∈ Icc 0 T0,∀ x ∈ Icc (-1:ℝ) 2,|G (t,x)| ≤ C ∧ |cX G t x| ≤ C ∧ |cXX G t x| ≤ C := by
  intro G
  set S1 := {q : ℝ × ℝ | q.1 ≤ T1}
  set S2 := {q : ℝ × ℝ | T1 ≤ q.1}
  have u1 := half_le_unique T1
  have u2 := half_ge_unique T1
  have K : IsCompact (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  -- on a line the slices are those of a piece
  have l1 : ∀ t,t ≤ T1 → (fun x => G (t,x))=fun x => g1 (t,x) := fun t h => funext fun x => by
    simp [G,twoPiece,h]
  have l2 : ∀ t,¬ t ≤ T1 → (fun x => G (t,x))=fun x => g2 (t,x) := fun t h => funext fun x => by
    simp [G,twoPiece,h]
  have cx1 : ∀ t,t ≤ T1 → ∀ x,cX G t x=cX g1 t x := fun t h x => by simp only [cX]; rw [l1 t h]
  have cx2 : ∀ t,¬ t ≤ T1 → ∀ x,cX G t x=cX g2 t x := fun t h x => by simp only [cX]; rw [l2 t h]
  have cxx1 : ∀ t,t ≤ T1 → ∀ x,cXX G t x=cXX g1 t x := fun t h x => by
    simp only [cXX]; rw [funext (cx1 t h)]
  have cxx2 : ∀ t,¬ t ≤ T1 → ∀ x,cXX G t x=cXX g2 t x := fun t h x => by
    simp only [cXX]; rw [funext (cx2 t h)]
  refine ⟨fun t x => ?_,?_⟩
  · by_cases h : t ≤ T1
    · obtain ⟨a,b,-,-⟩ := slice_piece u1 h1 (t:=t) (fun x => h) x
      rw [l1 t h,cx1 t h x,cxx1 t h x,funext (cx1 t h)]; exact ⟨a,b⟩
    · have h' : T1 ≤ t := le_of_lt (not_le.mp h)
      obtain ⟨a,b,-,-⟩ := slice_piece u2 h2 (t:=t) (fun x => h') x
      rw [l2 t h,cx2 t h x,cxx2 t h x,funext (cx2 t h)]; exact ⟨a,b⟩
  have bd : ∀ {S : Set (ℝ × ℝ)} (g : ℝ × ℝ → ℝ),ContinuousOn g S → IsClosed S →
      ∃ C,0 ≤ C ∧ ∀ q ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S,|g q| ≤ C := by
    intro S g hg hcl
    obtain ⟨C,hC⟩ := (K.inter_right hcl).exists_bound_of_continuousOn (hg.mono inter_subset_right)
    exact ⟨max C 0,le_max_right _ _,fun q hq => ((hC q hq).trans (le_max_left _ _))⟩
  have cl1 : IsClosed S1 := isClosed_le continuous_fst continuous_const
  have cl2 : IsClosed S2 := isClosed_le continuous_const continuous_fst
  obtain ⟨A0,a0,hA0⟩ := bd g1 h1.continuousOn cl1
  obtain ⟨A1,a1,hA1⟩ := bd (pdW S1 g1 (0,1)) (pdW_smooth u1 h1 _).continuousOn cl1
  obtain ⟨A2,a2,hA2⟩ := bd (pdW S1 (pdW S1 g1 (0,1)) (0,1)) (pdW_smooth u1 (pdW_smooth u1 h1 _) _).continuousOn cl1
  obtain ⟨B0,b0,hB0⟩ := bd g2 h2.continuousOn cl2
  obtain ⟨B1,b1,hB1⟩ := bd (pdW S2 g2 (0,1)) (pdW_smooth u2 h2 _).continuousOn cl2
  obtain ⟨B2,b2,hB2⟩ := bd (pdW S2 (pdW S2 g2 (0,1)) (0,1)) (pdW_smooth u2 (pdW_smooth u2 h2 _) _).continuousOn cl2
  refine ⟨A0+A1+A2+B0+B1+B2,by positivity,fun t ht x hx => ?_⟩
  have hq : ((t,x) : ℝ × ℝ) ∈ Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2 := ⟨ht,hx⟩
  by_cases h : t ≤ T1
  · obtain ⟨-,-,e1,e2⟩ := slice_piece u1 h1 (t:=t) (fun x => h) x
    have m : ((t,x) : ℝ × ℝ) ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S1 := ⟨hq,h⟩
    have eG : G (t,x)=g1 (t,x) := by simp [G,twoPiece,h]
    rw [eG,cx1 t h x,cxx1 t h x,e1,e2]
    exact ⟨(hA0 _ m).trans (by linarith),(hA1 _ m).trans (by linarith),(hA2 _ m).trans (by linarith)⟩
  · have h' : T1 ≤ t := le_of_lt (not_le.mp h)
    obtain ⟨-,-,e1,e2⟩ := slice_piece u2 h2 (t:=t) (fun x => h') x
    have m : ((t,x) : ℝ × ℝ) ∈ (Icc (0:ℝ) T0 ×ˢ Icc (-1:ℝ) 2) ∩ S2 := ⟨hq,h'⟩
    have eG : G (t,x)=g2 (t,x) := by simp [G,twoPiece,h]
    rw [eG,cx2 t h x,cxx2 t h x,e1,e2]
    exact ⟨(hB0 _ m).trans (by linarith),(hB1 _ m).trans (by linarith),(hB2 _ m).trans (by linarith)⟩

/-- `∂_tc`, taken on the piece (`t≤T_1` from the left). -/
def cT (T1 : ℝ) (c : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  twoPiece T1 (pdW {q : ℝ × ℝ | q.1 ≤ T1} c (1,0)) (pdW {q : ℝ × ℝ | T1 ≤ q.1} c (1,0))

theorem cT_slice {T1 : ℝ} {c : ℝ × ℝ → ℝ} (hc : PieceSmooth T1 c) (T0 : ℝ) :
    (∀ t x,HasDerivAt (fun x => cT T1 c (t,x)) (cX (cT T1 c) t x) x ∧
      HasDerivAt (fun x => cX (cT T1 c) t x) (cXX (cT T1 c) t x) x) ∧
    ∃ C,0 ≤ C ∧ ∀ t ∈ Icc 0 T0,∀ x ∈ Icc (-1:ℝ) 2,
      |cT T1 c (t,x)| ≤ C ∧ |cX (cT T1 c) t x| ≤ C ∧ |cXX (cT T1 c) t x| ≤ C :=
  twoPiece_slice (pdW_smooth (half_le_unique T1) hc.2.1 _) (pdW_smooth (half_ge_unique T1) hc.2.2 _) T0

/-- **Away from the corner, `∂_tc` is the time derivative**. -/
theorem cT_deriv {T1 : ℝ} {c : ℝ × ℝ → ℝ} (hc : PieceSmooth T1 c) {t : ℝ} (ht : t ≠ T1) (x : ℝ) :
    HasDerivAt (fun t => c (t,x)) (cT T1 c (t,x)) t := by
  have hl : HasDerivAt (fun t : ℝ => ((t,x) : ℝ × ℝ)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rcases lt_or_gt_of_ne ht with h|h
  · have hn : {q : ℝ × ℝ | q.1 ≤ T1} ∈ nhds ((t,x) : ℝ × ℝ) := by
      have ho : IsOpen {q : ℝ × ℝ | q.1<T1} := isOpen_lt continuous_fst continuous_const
      exact Filter.mem_of_superset (ho.mem_nhds (show ((t,x) : ℝ × ℝ).1<T1 from h)) fun q hq =>
        le_of_lt (show q.1<T1 from hq)
    have hd : HasFDerivAt c (fderivWithin ℝ c {q | q.1 ≤ T1} (t,x)) (t,x) := by
      have := ((hc.2.1.differentiableOn (by simp)) ((t,x) : ℝ × ℝ) (show ((t,x) : ℝ × ℝ).1 ≤ T1 from h.le)).hasFDerivWithinAt
      exact this.hasFDerivAt hn
    have e : cT T1 c (t,x)=fderivWithin ℝ c {q | q.1 ≤ T1} (t,x) (1,0) := by
      simp [cT,twoPiece,h.le,pdW]
    rw [e]; exact hd.comp_hasDerivAt t hl
  · have hn : {q : ℝ × ℝ | T1 ≤ q.1} ∈ nhds ((t,x) : ℝ × ℝ) := by
      have ho : IsOpen {q : ℝ × ℝ | T1<q.1} := isOpen_lt continuous_const continuous_fst
      exact Filter.mem_of_superset (ho.mem_nhds (show T1<((t,x) : ℝ × ℝ).1 from h)) fun q hq =>
        le_of_lt (show T1<q.1 from hq)
    have hd : HasFDerivAt c (fderivWithin ℝ c {q | T1 ≤ q.1} (t,x)) (t,x) := by
      have := ((hc.2.2.differentiableOn (by simp)) ((t,x) : ℝ × ℝ) (show T1 ≤ ((t,x) : ℝ × ℝ).1 from h.le)).hasFDerivWithinAt
      exact this.hasFDerivAt hn
    have e : cT T1 c (t,x)=fderivWithin ℝ c {q | T1 ≤ q.1} (t,x) (1,0) := by
      simp [cT,twoPiece,not_le.mpr h,pdW]
    rw [e]; exact hd.comp_hasDerivAt t hl

end
end SlabHeat3D
