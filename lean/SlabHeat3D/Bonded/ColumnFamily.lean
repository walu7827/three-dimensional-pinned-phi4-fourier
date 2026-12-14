import SlabHeat3D.Bonded.ProductCompare

/-! # M3, Lemma st-symbol: column limits of end-comparable families

Paper (proof of Lemma st-symbol): "… a Neumann series around `K^{-1}`
makes `Σ^{-1}` and its derivative exponentially banded; likewise on the
column."

The argument that defined the infinite column (`ColumnLimit.lean`) uses
only the slab/column end bound. Here it is run for any family of site
matrices `F n` with
`|F_N(i,k)-F_n(ιi,ιk)|≤C e^{-s₁d(i,k)} e^{-s₂depth(i)}` for every
placement `ι` of a slab in a column. This applies to `H=Σ^{-1}`
(`slab_column_inverse`) and to `N₃H` (`slab_column_n3stiff`), and gives
the column stiffness and the column `N₃H`, end-close to every slab and
invariant under normal translations.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

/-- A family of site matrices, one for each column length. -/
abbrev SiteFamily (M : ℕ) := (n : ℕ) → Site n M → Site n M → ℝ

/-- The slab/column end comparison of a family. -/
def EndComparable (F : SiteFamily M) (C s₁ s₂ : ℝ) : Prop :=
  ∀ {L N n : ℕ} (hLN : L+N≤n) (i k : Site N M),
    |F N i k-F n (slabSite hLN i) (slabSite hLN k)|≤
      C*Real.exp (-s₁*slabDistance i k)*Real.exp (-s₂*(depth i : ℝ))

/-- The centred column entries. -/
def famCol (F : SiteFamily M) (m : ℕ) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) : ℝ :=
  F (2*m) (colSite m z a) (colSite m w b)

variable {F : SiteFamily M} {C s₁ s₂ : ℝ} (hF : EndComparable F C s₁ s₂)
  (hC : 0≤C) (h1 : 0≤s₁) (h2 : 0<s₂)

theorem depth_colSite {m : ℕ} {z : ℤ} (hz : z.natAbs≤m) (a : Face M) :
    m-z.natAbs≤depth (colSite m z a) := by
  have := colSite_val hz a; unfold depth; omega

omit [NeZero M] in
theorem fam_factor_le {A B : ℕ} (hAB : B≤A) {d : ℝ} (hd : 0≤d) (hC : 0≤C) (h1 : 0≤s₁) (h2 : 0≤s₂) :
    C*Real.exp (-s₁*d)*Real.exp (-s₂*(A : ℝ))≤C*Real.exp (-s₂*(B : ℝ)) := by
  have e1 : Real.exp (-s₁*d)≤1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : Real.exp (-s₂*(A : ℝ))≤Real.exp (-s₂*(B : ℝ)) := by
    have : (B : ℝ)≤A := by exact_mod_cast hAB
    exact Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ C*1*Real.exp (-s₂*(B : ℝ)) := by gcongr
    _ = _ := by ring

include hF in
theorem fam_in_column (N c m : ℕ) (hc : c≤m) (hN : N≤c+m) (i k : Site N M) :
    |famCol F m ((i.1.val : ℤ)-c) i.2 ((k.1.val : ℤ)-c) k.2-F N i k|≤
      C*Real.exp (-s₁*slabDistance i k)*Real.exp (-s₂*(depth i : ℝ)) := by
  have hLN : (m-c)+N≤2*m := by omega
  have t := hF hLN i k
  have ei : slabSite hLN i=colSite m ((i.1.val : ℤ)-c) i.2 :=
    embed_colSite hLN i _ (by have := i.1.isLt; omega) (by omega)
  have ek : slabSite hLN k=colSite m ((k.1.val : ℤ)-c) k.2 :=
    embed_colSite hLN k _ (by have := k.1.isLt; omega) (by omega)
  rw [ei,ek,abs_sub_comm] at t
  exact t

include hF hC h1 h2 in
theorem fam_cauchy {m m' : ℕ} (hmm : m≤m') {z w : ℤ} (hz : z.natAbs≤m) (hw : w.natAbs≤m)
    (a b : Face M) :
    |famCol F m' z a w b-famCol F m z a w b|≤C*Real.exp (-s₂*((m-z.natAbs : ℕ) : ℝ)) := by
  have k := fam_in_column hF (2*m) m m' hmm (by omega) (colSite m z a) (colSite m w b)
  rw [colSite_val hz,colSite_val hw,add_sub_cancel_right,add_sub_cancel_right] at k
  refine k.trans (fam_factor_le (depth_colSite hz a) (slab_distance_nonneg _ _) hC h1 h2.le)

include hF hC h1 h2 in
theorem fam_cauchySeq (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    CauchySeq (fun k => famCol F (k+colStart z w) z a w b) := by
  refine cauchySeq_of_le_tendsto_0 (fun K : ℕ => 2*(C*Real.exp (-s₂*(K : ℝ)))) ?_ ?_
  · intro k l K hk hl
    have hz : z.natAbs≤K+colStart z w := by unfold colStart; omega
    have hw : w.natAbs≤K+colStart z w := by unfold colStart; omega
    have q1 := fam_cauchy hF hC h1 h2 (m:=K+colStart z w) (by omega : _≤k+colStart z w) hz hw a b
    have q2 := fam_cauchy hF hC h1 h2 (m:=K+colStart z w) (by omega : _≤l+colStart z w) hz hw a b
    have e : C*Real.exp (-s₂*((K+colStart z w-z.natAbs : ℕ) : ℝ))≤C*Real.exp (-s₂*(K : ℝ)) := by
      have : (K : ℝ)≤((K+colStart z w-z.natAbs : ℕ) : ℝ) := by
        exact_mod_cast (by unfold colStart; omega : K≤K+colStart z w-z.natAbs)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC
    rw [Real.dist_eq]
    refine (abs_sub_le _ (famCol F (K+colStart z w) z a w b) _).trans ?_
    rw [abs_sub_comm (famCol F (K+colStart z w) z a w b)]
    linarith
  · have : Tendsto (fun K : ℕ => Real.exp (-s₂*(K : ℝ))) atTop (𝓝 0) := by
      have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop h2
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).congr fun K => ?_
      simp only [Function.comp]; congr 1; ring
    have t := (this.const_mul C).const_mul 2
    rwa [mul_zero,mul_zero] at t

/-- **The column limit of a family.** -/
def famLim (F : SiteFamily M) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) : ℝ :=
  limUnder atTop (fun k => famCol F (k+colStart z w) z a w b)

include hF hC h1 h2 in
theorem fam_tendsto (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    Tendsto (fun m => famCol F m z a w b) atTop (𝓝 (famLim F z a w b)) :=
  (tendsto_add_atTop_iff_nat (colStart z w)).1 (fam_cauchySeq hF hC h1 h2 z a w b).tendsto_limUnder

include hF hC h1 h2 in
/-- **The column limit is end-close to every slab.** -/
theorem fam_slab_limit (N c : ℕ) (i k : Site N M) :
    |famLim F ((i.1.val : ℤ)-c) i.2 ((k.1.val : ℤ)-c) k.2-F N i k|≤
      C*Real.exp (-s₁*slabDistance i k)*Real.exp (-s₂*(depth i : ℝ)) := by
  have t := ((fam_tendsto hF hC h1 h2 ((i.1.val : ℤ)-c) i.2 ((k.1.val : ℤ)-c) k.2).sub_const
    (F N i k)).abs
  exact le_of_tendsto t (eventually_atTop.2 ⟨c+N,fun m hm =>
    fam_in_column hF N c m (by omega) (by omega) i k⟩)

include hF hC h1 h2 in
/-- **The column limit is invariant under normal translations.** -/
theorem famLim_shift (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    famLim F (z+1) a (w+1) b=famLim F z a w b := by
  have bound (m : ℕ) (hm : colStart z w+1≤m) :
      |famLim F (z+1) a (w+1) b-famLim F z a w b|≤2*(C*Real.exp (-s₂*((m-(z.natAbs+1) : ℕ) : ℝ))) := by
    have hz : (z+1).natAbs≤m := by unfold colStart at hm; omega
    have hw : (w+1).natAbs≤m := by unfold colStart at hm; omega
    let i := colSite m (z+1) a
    let j := colSite m (w+1) b
    have vi := colSite_val hz a
    have vj := colSite_val hw b
    have k1 := fam_slab_limit hF hC h1 h2 (2*m) m i j
    have k2 := fam_slab_limit hF hC h1 h2 (2*m) (m+1) i j
    have ei : (i.1.val : ℤ)-m=z+1 := by simp only [i]; omega
    have ej : (j.1.val : ℤ)-m=w+1 := by simp only [j]; omega
    have ei' : (i.1.val : ℤ)-((m+1 : ℕ) : ℤ)=z := by simp only [i]; push_cast; omega
    have ej' : (j.1.val : ℤ)-((m+1 : ℕ) : ℤ)=w := by simp only [j]; push_cast; omega
    rw [ei,ej] at k1; rw [ei',ej'] at k2
    have hmin : m-(z.natAbs+1)≤depth i := by simp only [i,depth] at vi ⊢; omega
    have e := fam_factor_le hmin (slab_distance_nonneg i j) hC h1 h2.le
    refine (abs_sub_le _ (F (2*m) i j) _).trans ?_
    rw [abs_sub_comm (F (2*m) i j)]
    replace k1 : |famLim F (z+1) a (w+1) b-_|≤_ := k1
    replace k2 : |famLim F z a w b-_|≤_ := k2
    linarith
  have t : Tendsto (fun m : ℕ => 2*(C*Real.exp (-s₂*((m-(z.natAbs+1) : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have t0 : Tendsto (fun m : ℕ => ((m-(z.natAbs+1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat _)
    have t1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (t0.const_mul_atTop h2)
    have t2 := (t1.const_mul C).const_mul 2
    simp only [mul_zero] at t2
    refine t2.congr fun m => ?_
    simp only [Function.comp]; congr 3; ring
  have := ge_of_tendsto t (eventually_atTop.2 ⟨colStart z w+1,bound⟩)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ### The column stiffness and the column `N₃H` -/

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

/-- The stiffness family `n ↦ H_n`. -/
def stiffFam (M : ℕ) [NeZero M] (ν g ε : ℝ) : SiteFamily M := fun n => exactStiffness n M ν g ε
/-- The family `n ↦ (N₃H)_n`. -/
def n3StiffFam (M : ℕ) [NeZero M] (ν g ε : ℝ) : SiteFamily M := fun n => n3Stiff n M ν g ε

include hν hg he in
theorem stiffFam_comparable (hsm : ε*n3W ν g≤1/2) :
    EndComparable (stiffFam M ν g ε) (inverseConst ν g) (slabDecayRate ν g/12) (slabDecayRate ν g/6) := by
  intro L N n hLN i k
  have := slab_column_inverse hν hg he hLN hsm i k
  simp only [stiffFam]
  convert this using 3 <;> ring_nf

include hν hg he in
theorem n3StiffFam_comparable (hsm : ε*n3W ν g≤1/2) :
    EndComparable (n3StiffFam M ν g ε) (productConst ν g) (slabDecayRate ν g/24) (slabDecayRate ν g/6) := by
  intro L N n hLN i k
  have := slab_column_n3stiff hν hg he hLN hsm i k
  simp only [n3StiffFam]
  convert this using 3 <;> ring_nf

include hν hg he in
/-- **The column stiffness**: `H` on the infinite column, end-close to the
stiffness of every slab and invariant under normal translations. -/
theorem column_stiffness (hsm : ε*n3W ν g≤1/2) :
    (∀ (N c : ℕ) (i k : Site N M),
      |famLim (stiffFam M ν g ε) ((i.1.val : ℤ)-c) i.2 ((k.1.val : ℤ)-c) k.2-exactStiffness N M ν g ε i k|≤
        inverseConst ν g*Real.exp (-(slabDecayRate ν g/12)*slabDistance i k)*
          Real.exp (-(slabDecayRate ν g/6)*(depth i : ℝ))) ∧
    ∀ z a w b,famLim (stiffFam M ν g ε) (z+1) a (w+1) b=famLim (stiffFam M ν g ε) z a w b := by
  have a0 := slab_decay_pos hν hg
  have hF : EndComparable (stiffFam M ν g ε) (inverseConst ν g) (slabDecayRate ν g/12)
    (slabDecayRate ν g/6) := stiffFam_comparable hν hg he hsm
  have C0 : 0 ≤ inverseConst ν g := by
    have := excessConst_nonneg hν hg; have := stiffW_nonneg hν hg; unfold inverseConst geomQ; positivity
  exact ⟨fun N c i k => fam_slab_limit hF C0 (by positivity) (by positivity) N c i k,
    fun z a w b => famLim_shift hF C0 (by positivity) (by positivity) z a w b⟩

include hν hg he in
/-- **The column `N₃H`**, end-close to `N₃H` of every slab and invariant
under normal translations. -/
theorem column_n3stiff (hsm : ε*n3W ν g≤1/2) :
    (∀ (N c : ℕ) (i k : Site N M),
      |famLim (n3StiffFam M ν g ε) ((i.1.val : ℤ)-c) i.2 ((k.1.val : ℤ)-c) k.2-n3Stiff N M ν g ε i k|≤
        productConst ν g*Real.exp (-(slabDecayRate ν g/24)*slabDistance i k)*
          Real.exp (-(slabDecayRate ν g/6)*(depth i : ℝ))) ∧
    ∀ z a w b,famLim (n3StiffFam M ν g ε) (z+1) a (w+1) b=famLim (n3StiffFam M ν g ε) z a w b := by
  have a0 := slab_decay_pos hν hg
  have hF : EndComparable (n3StiffFam M ν g ε) (productConst ν g) (slabDecayRate ν g/24)
    (slabDecayRate ν g/6) := n3StiffFam_comparable hν hg he hsm
  have C0 : 0 ≤ productConst ν g := by
    have := excessConst_nonneg hν hg; have := stiffW_nonneg hν hg; have := cc_nonneg hν hg
    have := slab_green_bound_pos hν hg
    have : 0 ≤ inverseConst ν g := by unfold inverseConst geomQ; positivity
    unfold productConst geomQ; positivity
  exact ⟨fun N c i k => fam_slab_limit hF C0 (by positivity) (by positivity) N c i k,
    fun z a w b => famLim_shift hF C0 (by positivity) (by positivity) z a w b⟩

end
end SlabHeat3D.Bonded
