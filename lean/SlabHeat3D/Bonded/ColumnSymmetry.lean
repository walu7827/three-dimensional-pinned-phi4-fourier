import SlabHeat3D.Bonded.ColumnFamily

/-! # M3, Lemma st-symbol: the column `N₃H` is mirror symmetric

Paper (proof of Lemma st-symbol): "… which defines the infinite column,
invariant under normal translations and the mirror. … On the column,
`N_3H` is an even convolution in the normal direction".

`Σ`, `N₃` are mirror invariant on every finite column (`moment_mirror`),
hence so are `H=Σ^{-1}` and `N₃H`; a family invariant on every column has
a mirror invariant column limit. With the translation invariance this
makes the normal kernel of the column `N₃H` even.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Filter Topology Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
theorem cov_mirror {n : ℕ} (i k : Site n M) :
    SlabHeat3D.gibbsCov n M ν g ε (normalMirror i) (normalMirror k)=SlabHeat3D.gibbsCov n M ν g ε i k := by
  rw [cov_moment,cov_moment]; exact moment_mirror hν hg he 1 i k

include hν hg he in
theorem n3_mirror {n : ℕ} (i k : Site n M) :
    SlabHeat3D.gibbsN3 n M ν g ε (normalMirror i) (normalMirror k)=SlabHeat3D.gibbsN3 n M ν g ε i k := by
  rw [n3_moment,n3_moment]; exact moment_mirror hν hg he 3 i k

include hν hg he in
theorem stiffness_mirror {n : ℕ} (i k : Site n M) :
    exactStiffness n M ν g ε (normalMirror i) (normalMirror k)=exactStiffness n M ν g ε i k := by
  have hs : (SlabHeat3D.gibbsCov n M ν g ε).submatrix normalMirror normalMirror=SlabHeat3D.gibbsCov n M ν g ε := by
    ext x y; exact cov_mirror hν hg he x y
  have := Matrix.inv_submatrix_equiv (SlabHeat3D.gibbsCov n M ν g ε) (normalMirror (n:=n) (M:=M)) normalMirror
  rw [hs] at this
  have h2 := congrFun (congrFun this i) k
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

include hν hg he in
theorem n3Stiff_mirror {n : ℕ} (i k : Site n M) :
    n3Stiff n M ν g ε (normalMirror i) (normalMirror k)=n3Stiff n M ν g ε i k := by
  unfold n3Stiff
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (normalMirror (n:=n) (M:=M))]
  refine sum_congr rfl fun j _ => ?_
  rw [n3_mirror hν hg he,stiffness_mirror hν hg he]

theorem mirror_colSite {m : ℕ} {z : ℤ} (hz : z.natAbs≤m) (a : Face M) :
    normalMirror (colSite m z a)=colSite m (-z) a := by
  have := colSite_val hz a
  rw [normalMirror_apply]
  simp only [colSite] at this ⊢
  refine Prod.ext ?_ rfl
  ext; simp only [Fin.val_rev]; omega

variable {F : SiteFamily M} {C s₁ s₂ : ℝ}

/-- A family invariant under the normal mirror on every column. -/
def MirrorInv (F : SiteFamily M) : Prop :=
  ∀ n (i k : Site n M),F n (normalMirror i) (normalMirror k)=F n i k

theorem famLim_mirror (hF : EndComparable F C s₁ s₂) (hC : 0≤C) (h1 : 0≤s₁) (h2 : 0<s₂)
    (hm : MirrorInv F) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    famLim F (-z) a (-w) b=famLim F z a w b := by
  refine tendsto_nhds_unique (fam_tendsto hF hC h1 h2 (-z) a (-w) b) ?_
  refine (fam_tendsto hF hC h1 h2 z a w b).congr' (eventually_atTop.2 ⟨colStart z w,fun m hm' => ?_⟩)
  have hz : z.natAbs≤m := by unfold colStart at hm'; omega
  have hw : w.natAbs≤m := by unfold colStart at hm'; omega
  unfold famCol
  rw [← hm,mirror_colSite hz,mirror_colSite hw]

include hν hg he in
/-- **The column `N₃H` is invariant under the normal mirror.** -/
theorem column_n3stiff_mirror (hsm : ε*n3W ν g≤1/2) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    famLim (n3StiffFam M ν g ε) (-z) a (-w) b=famLim (n3StiffFam M ν g ε) z a w b := by
  have a0 := slab_decay_pos hν hg
  have hF : EndComparable (n3StiffFam M ν g ε) (productConst ν g) (slabDecayRate ν g/24)
    (slabDecayRate ν g/6) := n3StiffFam_comparable hν hg he hsm
  have C0 : 0 ≤ productConst ν g := by
    have := excessConst_nonneg hν hg; have := stiffW_nonneg hν hg; have := cc_nonneg hν hg
    have := slab_green_bound_pos hν hg
    have : 0 ≤ inverseConst ν g := by unfold inverseConst geomQ; positivity
    unfold productConst geomQ; positivity
  exact famLim_mirror hF C0 (by positivity) (by positivity)
    (fun n i k => n3Stiff_mirror hν hg he i k) z a w b

include hν hg he in
/-- **The normal kernel of the column `N₃H` is even**: with
`κ(m;a,b)=(N₃H)^col_{(m,a),(0,b)}`, translation and mirror invariance give
`(N₃H)^col_{(z,a),(w,b)}=κ(z-w;a,b)` and `κ(-m;a,b)=κ(m;a,b)`. -/
theorem column_n3stiff_kernel (hsm : ε*n3W ν g≤1/2) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    famLim (n3StiffFam M ν g ε) z a w b=famLim (n3StiffFam M ν g ε) (z-w) a 0 b ∧
      famLim (n3StiffFam M ν g ε) (-(z-w)) a 0 b=famLim (n3StiffFam M ν g ε) (z-w) a 0 b := by
  have a0 := slab_decay_pos hν hg
  have sh := (column_n3stiff (M:=M) hν hg he hsm).2
  have shift (t : ℕ) (u v : ℤ) : famLim (n3StiffFam M ν g ε) (u+t) a (v+t) b=
      famLim (n3StiffFam M ν g ε) u a v b := by
    induction t with
    | zero => simp
    | succ t ih => push_cast; rw [← add_assoc,← add_assoc,sh,ih]
  have trans (u v t : ℤ) : famLim (n3StiffFam M ν g ε) (u+t) a (v+t) b=
      famLim (n3StiffFam M ν g ε) u a v b := by
    rcases Int.eq_nat_or_neg t with ⟨t,rfl|rfl⟩
    · exact shift t u v
    · have := shift t (u-t) (v-t)
      simp only [sub_add_cancel] at this
      rw [this]; congr 1
  constructor
  · have := trans (z-w) 0 w
    simp only [sub_add_cancel,zero_add] at this
    exact this
  · have m := column_n3stiff_mirror hν hg he hsm (z-w) a 0 b
    simpa using m

end
end SlabHeat3D.Bonded
