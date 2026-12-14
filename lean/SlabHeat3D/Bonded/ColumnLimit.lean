import SlabHeat3D.Bonded.CutMixed

/-! # M3, Lemma st-symbol: the infinite column

Paper (proof of Lemma st-symbol): "The same estimate shows that longer
columns form a Cauchy sequence, which defines the infinite column,
invariant under normal translations and the mirror."

The column with `2m+1` layers is centred at layer `m`; `colSite m z a` is
its site at normal position `z` relative to the centre. The moments
`μ[q_i^p q_j]` (`p=1`: `Σ`, `p=3`: `N₃`) of these columns converge, by
`slab_column_two_point` with the shorter column as the slab. The limit
`colLim` is compared with every finite slab by an end bound, and is
invariant under normal translations and under the normal mirror (the
Gibbs measure is mirror invariant, `gibbs_mirror`).
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The normal mirror -/

section Mirror
variable {n M : ℕ} [NeZero M]

/-- The normal mirror `l ↦ n-l` of the sites. -/
def normalMirror : Site n M ≃ Site n M := Fin.revPerm.prodCongr (Equiv.refl _)

@[simp] theorem normalMirror_apply (s : Site n M) : normalMirror s=(s.1.rev,s.2) := rfl

theorem potential_mirror (ν g ε : ℝ) (q : Field n M) :
    SlabHeat3D.potential ν g ε (fun s => q (normalMirror s))=SlabHeat3D.potential ν g ε q := by
  unfold SlabHeat3D.potential
  have e1 := Equiv.sum_comp (normalMirror (n:=n) (M:=M)) (fun s => ν^2*q s^2/2+ε*q s^4/4)
  have e2 := Equiv.sum_comp (normalMirror (n:=n) (M:=M))
    (fun s => (q (s.1,shiftY s.2)-q s)^2+(q (s.1,shiftZ s.2)-q s)^2)
  have e3 := Equiv.sum_comp (Fin.revPerm (n:=n))
    (fun j : Fin n => ∑ a : Face M,(q (j.succ,a)-q (j.castSucc,a))^2)
  simp only [normalMirror_apply,Fin.revPerm_apply] at e1 e2 e3
  simp only [normalMirror_apply,Fin.rev_succ,Fin.rev_castSucc]
  rw [e1,e2,← e3]
  congr 3
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun (a : Face M) _ => ?_
  ring

theorem weight_mirror (ν g ε : ℝ) (q p : Field n M) :
    SlabHeat3D.weight ν g ε (fun s => q (normalMirror s)) (fun s => p (normalMirror s))=
      SlabHeat3D.weight ν g ε q p := by
  unfold SlabHeat3D.weight SlabHeat3D.hamiltonian
  rw [potential_mirror]
  congr 3
  exact Equiv.sum_comp (normalMirror (n:=n) (M:=M)) (fun s => p s^2/2)

def mirrorField : Field n M ≃ᵐ Field n M :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (normalMirror (n:=n) (M:=M)).symm

theorem mirrorField_apply (q : Field n M) (s : Site n M) : mirrorField q s=q (normalMirror s) := by
  simp [mirrorField,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]

def mirrorPhase : Phase n M ≃ᵐ Phase n M := MeasurableEquiv.prodCongr mirrorField mirrorField

theorem mirrorPhase_preserving : MeasurePreserving (mirrorPhase (n:=n) (M:=M)) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).prod
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _)

/-- **The Gibbs measure is invariant under the normal mirror.** -/
theorem gibbs_mirror {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (f : Phase n M → ℝ) :
    ∫ x,f (mirrorPhase x) ∂SlabHeat3D.gibbs n M ν g ε=∫ x,f x ∂SlabHeat3D.gibbs n M ν g ε := by
  rw [gibbs_integral_eq hν hg he,gibbs_integral_eq hν hg he]
  congr 1
  have key := (mirrorPhase_preserving (n:=n) (M:=M)).integral_comp'
    (fun x : Phase n M => SlabHeat3D.weight ν g ε x.1 x.2*f x)
  rw [← key]
  congr 1; funext x
  have h1 : (mirrorPhase x).1=fun s => x.1 (normalMirror s) := funext (mirrorField_apply x.1)
  have h2 : (mirrorPhase x).2=fun s => x.2 (normalMirror s) := funext (mirrorField_apply x.2)
  simp only [h1,h2,weight_mirror]

theorem moment_mirror {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (p : ℕ) (i j : Site n M) :
    ∫ x,x.1 (normalMirror i)^p*x.1 (normalMirror j) ∂SlabHeat3D.gibbs n M ν g ε=
      ∫ x,x.1 i^p*x.1 j ∂SlabHeat3D.gibbs n M ν g ε := by
  rw [← gibbs_mirror hν hg he (fun x => x.1 i^p*x.1 j)]
  congr 1; funext x
  show _=mirrorField x.1 i^p*mirrorField x.1 j
  rw [mirrorField_apply,mirrorField_apply]

end Mirror

/-! ### Centred columns -/

variable {M : ℕ} [NeZero M]

/-- The site at normal position `z` (relative to the centre) of the column
with `2m+1` layers. -/
def colSite (m : ℕ) (z : ℤ) (a : Face M) : Site (2*m) M :=
  (⟨min (z+m).toNat (2*m),Nat.lt_succ_of_le (min_le_right _ _)⟩,a)

/-- The moment `μ[q_{(z,a)}^p q_{(w,b)}]` of the centred column. -/
def colMom (M : ℕ) [NeZero M] (ν g ε : ℝ) (p m : ℕ) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) : ℝ :=
  ∫ x,x.1 (colSite m z a)^p*x.1 (colSite m w b) ∂SlabHeat3D.gibbs (2*m) M ν g ε

theorem colSite_val {m : ℕ} {z : ℤ} (hz : z.natAbs≤m) (a : Face M) :
    ((colSite m z a).1.val : ℤ)=z+m := by
  simp only [colSite]; omega

/-- A slab placed at offset `L` in a column of length `n` has its layer `l`
at the centred position `l+L-c` of the column centred at `c`. -/
theorem embed_colSite {N L m : ℕ} (hLN : L+N≤2*m) (s : Site N M) (z : ℤ) (hz : z.natAbs≤m)
    (hs : (s.1.val : ℤ)+L=z+m) : slabSite hLN s=colSite m z s.2 := by
  simp only [slabSite,slabLayer,colSite,Prod.mk.injEq,and_true]
  ext; simp only; omega

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) {p : ℕ} (hp : Odd p) (hp4 : p≤4)

local notation "r" => slabDecayRate ν g
local notation "Cc" => 2*cutConst ν g

omit [NeZero M] in
theorem end_factor_le {C ρ d : ℝ} (C0 : 0≤C) (r0 : 0≤ρ) (hd : 0≤d) {A B : ℕ} (h : B≤A) :
    C*Real.exp (-ρ*d/3)*Real.exp (-ρ*(A : ℝ)/6)≤C*Real.exp (-ρ*(B : ℝ)/6) := by
  have h1 : Real.exp (-ρ*d/3)≤1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : Real.exp (-ρ*(A : ℝ)/6)≤Real.exp (-ρ*(B : ℝ)/6) := by
    have : (B : ℝ)≤A := by exact_mod_cast h
    exact Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ C*1*Real.exp (-ρ*(B : ℝ)/6) := by gcongr
    _ = _ := by ring

include hν hg in
theorem cc_nonneg : 0≤2*cutConst ν g := by
  have := splitConst_nonneg hν hg
  have a0 := (slab_decay_pos hν hg).le
  unfold cutConst; positivity

include hν hg he hp hp4 in
/-- Every finite slab, placed with its layer `l` at centred position `l-c`
of a long column, is end-close to that column. -/
theorem slab_in_column (N c m : ℕ) (hc : c≤m) (hN : N≤c+m) (i j : Site N M) :
    |colMom M ν g ε p m ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2-
        ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g ε|≤
      Cc*Real.exp (-r*slabDistance i j/3)*Real.exp (-r*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
  have hLN : (m-c)+N≤2*m := by omega
  have k := slab_column_two_point (L:=m-c) hν hg he hp hp4 hLN i j
  have ei : slabSite hLN i=colSite m ((i.1.val : ℤ)-c) i.2 :=
    embed_colSite hLN i _ (by have := i.1.isLt; omega) (by omega)
  have ej : slabSite hLN j=colSite m ((j.1.val : ℤ)-c) j.2 :=
    embed_colSite hLN j _ (by have := j.1.isLt; omega) (by omega)
  rw [ei,ej] at k
  exact k

include hν hg he hp hp4 in
/-- **Longer columns form a Cauchy sequence.** -/
theorem col_cauchy {m m' : ℕ} (hmm : m≤m') {z w : ℤ} (hz : z.natAbs≤m) (hw : w.natAbs≤m)
    (a b : Face M) :
    |colMom M ν g ε p m' z a w b-colMom M ν g ε p m z a w b|≤
      Cc*Real.exp (-r*((m-z.natAbs : ℕ) : ℝ)/6) := by
  have a0 := (slab_decay_pos hν hg).le
  have k := slab_in_column hν hg he hp hp4 (2*m) m m' hmm (by omega) (colSite m z a) (colSite m w b)
  rw [colSite_val hz,colSite_val hw,add_sub_cancel_right,add_sub_cancel_right] at k
  have e1 : colSite m z a=colSite m z (colSite m z a).2 := rfl
  have hd : 0≤slabDistance (colSite m z a) (colSite m w b) := by
    unfold slabDistance slabSteps; positivity
  refine k.trans ?_
  have hmin : m-z.natAbs≤min (colSite m z a).1.val (2*m-(colSite m z a).1.val) := by
    have := colSite_val hz a; omega
  have C0 := cc_nonneg hν hg
  exact end_factor_le C0 a0 hd hmin

/-- The centre offset after which both positions lie in the column. -/
def colStart (z w : ℤ) : ℕ := max z.natAbs w.natAbs

include hν hg he hp hp4 in
theorem col_cauchySeq (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    CauchySeq (fun k => colMom M ν g ε p (k+colStart z w) z a w b) := by
  have a0 := slab_decay_pos hν hg
  have C0 := cc_nonneg hν hg
  refine cauchySeq_of_le_tendsto_0 (fun K : ℕ => 2*(Cc*Real.exp (-r*(K : ℝ)/6))) ?_ ?_
  · intro k l K hk hl
    have hz : z.natAbs≤K+colStart z w := by unfold colStart; omega
    have hw : w.natAbs≤K+colStart z w := by unfold colStart; omega
    have h1 := col_cauchy hν hg he hp hp4 (m:=K+colStart z w) (by omega : _≤k+colStart z w) hz hw a b
    have h2 := col_cauchy hν hg he hp hp4 (m:=K+colStart z w) (by omega : _≤l+colStart z w) hz hw a b
    have e : Real.exp (-r*((K+colStart z w-z.natAbs : ℕ) : ℝ)/6)≤Real.exp (-r*(K : ℝ)/6) := by
      have : (K : ℝ)≤((K+colStart z w-z.natAbs : ℕ) : ℝ) := by
        exact_mod_cast (by unfold colStart; omega : K≤K+colStart z w-z.natAbs)
      exact Real.exp_le_exp.2 (by nlinarith)
    rw [Real.dist_eq]
    refine (abs_sub_le _ (colMom M ν g ε p (K+colStart z w) z a w b) _).trans ?_
    rw [abs_sub_comm (colMom M ν g ε p (K+colStart z w) z a w b)]
    have C0' := mul_le_mul_of_nonneg_left e C0
    linarith
  · have : Tendsto (fun K : ℕ => Real.exp (-r*(K : ℝ)/6)) atTop (𝓝 0) := by
      have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by positivity : 0<r/6)
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).congr fun K => ?_
      simp only [Function.comp]; congr 1; ring
    have t := (this.const_mul Cc).const_mul 2
    rwa [mul_zero,mul_zero] at t

/-- **The infinite column**: the limit of the centred column moments. -/
def colLim (M : ℕ) [NeZero M] (ν g ε : ℝ) (p : ℕ) (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) : ℝ :=
  limUnder atTop (fun k => colMom M ν g ε p (k+colStart z w) z a w b)

include hν hg he hp hp4 in
theorem col_tendsto (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    Tendsto (fun m => colMom M ν g ε p m z a w b) atTop (𝓝 (colLim M ν g ε p z a w b)) := by
  have t := (col_cauchySeq hν hg he hp hp4 z a w b).tendsto_limUnder
  exact (tendsto_add_atTop_iff_nat (colStart z w)).1 t

include hν hg he hp hp4 in
/-- **Every finite slab is end-close to the infinite column**: placing the
layer `l` at centred position `l-c` (any `c`),
`|Σ^col(l-c,l'-c)-Σ^slab(l,l')|≤C e^{-s d(i,j)} e^{-s min(l,N-l)}`. -/
theorem slab_column_limit (N c : ℕ) (i j : Site N M) :
    |colLim M ν g ε p ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2-
        ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g ε|≤
      Cc*Real.exp (-r*slabDistance i j/3)*Real.exp (-r*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
  have t := ((col_tendsto hν hg he hp hp4 ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2).sub_const
    (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g ε)).abs
  refine le_of_tendsto t (eventually_atTop.2 ⟨c+N,fun m hm => ?_⟩)
  exact slab_in_column hν hg he hp hp4 N c m (by omega) (by omega) i j

include hν hg he hp hp4 in
/-- **The infinite column is invariant under normal translations.** -/
theorem colLim_shift (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    colLim M ν g ε p (z+1) a (w+1) b=colLim M ν g ε p z a w b := by
  have a0 := slab_decay_pos hν hg
  have C0 := cc_nonneg hν hg
  -- both limits are approached along the columns `2m`, read with centre `m` and `m+1`
  have bound (m : ℕ) (hm : colStart z w+1≤m) :
      |colLim M ν g ε p (z+1) a (w+1) b-colLim M ν g ε p z a w b|≤
        2*(Cc*Real.exp (-r*((m-(z.natAbs+1) : ℕ) : ℝ)/6)) := by
    have hz : (z+1).natAbs≤m := by unfold colStart at hm; omega
    have hw : (w+1).natAbs≤m := by unfold colStart at hm; omega
    let i := colSite m (z+1) a
    let j := colSite m (w+1) b
    have vi := colSite_val hz a
    have vj := colSite_val hw b
    have k1 := slab_column_limit hν hg he hp hp4 (2*m) m i j
    have k2 := slab_column_limit hν hg he hp hp4 (2*m) (m+1) i j
    have ei : (i.1.val : ℤ)-m=z+1 := by simp only [i]; omega
    have ej : (j.1.val : ℤ)-m=w+1 := by simp only [j]; omega
    have ei' : (i.1.val : ℤ)-((m+1 : ℕ) : ℤ)=z := by simp only [i]; push_cast; omega
    have ej' : (j.1.val : ℤ)-((m+1 : ℕ) : ℤ)=w := by simp only [j]; push_cast; omega
    rw [ei,ej] at k1; rw [ei',ej'] at k2
    have hd : 0≤slabDistance i j := by unfold slabDistance slabSteps; positivity
    have hmin : m-(z.natAbs+1)≤min i.1.val (2*m-i.1.val) := by simp only [i] at vi ⊢; omega
    have e : Cc*Real.exp (-r*slabDistance i j/3)*Real.exp (-r*((min i.1.val (2*m-i.1.val) : ℕ) : ℝ)/6)≤
        Cc*Real.exp (-r*((m-(z.natAbs+1) : ℕ) : ℝ)/6) := by
      exact end_factor_le C0 a0.le hd hmin
    refine (abs_sub_le _ (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs (2*m) M ν g ε) _).trans ?_
    rw [abs_sub_comm (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs (2*m) M ν g ε)]
    replace k1 : |colLim M ν g ε p (z+1) a (w+1) b-_|≤_ := k1
    replace k2 : |colLim M ν g ε p z a w b-_|≤_ := k2
    linarith
  have t : Tendsto (fun m : ℕ => 2*(Cc*Real.exp (-r*((m-(z.natAbs+1) : ℕ) : ℝ)/6))) atTop (𝓝 0) := by
    have t0 : Tendsto (fun m : ℕ => ((m-(z.natAbs+1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat _)
    have t1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (t0.const_mul_atTop (by positivity : 0<r/6))
    have t2 := (t1.const_mul Cc).const_mul 2
    simp only [mul_zero] at t2
    refine t2.congr fun m => ?_
    simp only [Function.comp]; congr 3; ring
  have := ge_of_tendsto t (eventually_atTop.2 ⟨colStart z w+1,bound⟩)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

include hν hg he hp hp4 in
/-- **The infinite column is invariant under the normal mirror.** -/
theorem colLim_mirror (z : ℤ) (a : Face M) (w : ℤ) (b : Face M) :
    colLim M ν g ε p (-z) a (-w) b=colLim M ν g ε p z a w b := by
  refine tendsto_nhds_unique (col_tendsto hν hg he hp hp4 (-z) a (-w) b) ?_
  refine (col_tendsto hν hg he hp hp4 z a w b).congr' (eventually_atTop.2 ⟨colStart z w,fun m hm => ?_⟩)
  have hz : z.natAbs≤m := by unfold colStart at hm; omega
  have hw : w.natAbs≤m := by unfold colStart at hm; omega
  unfold colMom
  rw [← moment_mirror hν hg he p (colSite m z a) (colSite m w b)]
  have e (y : ℤ) (hy : y.natAbs≤m) (c : Face M) : normalMirror (colSite m y c)=colSite m (-y) c := by
    have := colSite_val hy c
    simp only [normalMirror_apply,colSite,Prod.mk.injEq,and_true] at this ⊢
    ext; simp only [Fin.val_rev]; omega
  rw [e z hz a,e w hw b]

/-! ### The quartic coefficient: Lipschitz end bounds -/

omit [NeZero M] in
theorem quartGap_lip_aux {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ e ∈ Set.Icc (0:ℝ) 1,∃ D,HasDerivWithinAt f D (Set.Icc 0 1) e ∧ |D|≤C)
    {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) : |f e-f 0|≤C*e := by
  choose! D hD hDC using hf
  have k := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun x hx => by rw [Real.norm_eq_abs]; exact hDC x hx) (Set.left_mem_Icc.2 zero_le_one) he
  simpa [Real.norm_eq_abs,abs_of_nonneg he.1] using k

/-- **Lipschitz form of the quartic derivative bound** for the
slab-minus-column moment: `|δ(ε)-δ(0)|≤ε·C e^{-s d(i,j)} e^{-s min(i,N-i)}`. -/
theorem slab_column_quartic_lip {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {p : ℕ} (hp : Odd p) (hp4 : p≤4)
    {L N n : ℕ} (hLN : L+N≤n) (i j : Site N M) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    |quartGap hLN M ν g p i j e-quartGap hLN M ν g p i j 0|≤
      2*mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
        Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24)*e :=
  quartGap_lip_aux (fun x hx => slab_column_quartic_deriv hν hg hp hp4 hLN i j hx) he

/-- **The infinite column, Lipschitz in the quartic coefficient.** The
slab-minus-infinite-column moment changes between `0` and `ε` by at most
`ε` times an end bound. -/
theorem slab_column_limit_lip {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {p : ℕ} (hp : Odd p) (hp4 : p≤4)
    (N c : ℕ) (i j : Site N M) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    |(colLim M ν g e p ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2-
        ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g e)-
      (colLim M ν g 0 p ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2-
        ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g 0)|≤
      2*mixConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/12)*
        Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24)*e := by
  have te := col_tendsto hν hg he.1 hp hp4 ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2
  have t0 := col_tendsto hν hg le_rfl hp hp4 ((i.1.val : ℤ)-c) i.2 ((j.1.val : ℤ)-c) j.2
  have t := (((te.sub_const (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g e)).sub
    (t0.sub_const (∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g 0)))).abs
  refine le_of_tendsto t (eventually_atTop.2 ⟨c+N,fun m hm => ?_⟩)
  have hLN : (m-c)+N≤2*m := by omega
  have k := slab_column_quartic_lip hν hg hp hp4 hLN i j he
  have ei : slabSite hLN i=colSite m ((i.1.val : ℤ)-c) i.2 :=
    embed_colSite hLN i _ (by have := i.1.isLt; omega) (by omega)
  have ej : slabSite hLN j=colSite m ((j.1.val : ℤ)-c) j.2 :=
    embed_colSite hLN j _ (by have := j.1.isLt; omega) (by omega)
  unfold quartGap at k
  rw [ei,ej] at k
  exact k

end
end SlabHeat3D.Bonded
