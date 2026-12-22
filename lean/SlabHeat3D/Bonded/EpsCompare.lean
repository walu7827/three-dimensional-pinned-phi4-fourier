import SlabHeat3D.Bonded.EpsBanded

/-! # M3, Lemma st-symbol: the slab-minus-column differences are `ε`-Lipschitz

Paper (proof of Lemma st-symbol): "the differences of the kernels and
their derivatives are at most `C exp[-s(dist(i,j)+min(i,n-i))]` … The
difference between the slab inverse and the restricted column inverse is
end-bounded: multiply the restricted column inverse by the slab
covariance; the excess over the identity consists of the end difference
just proved and of convolutions crossing the ends and returning, and
multiplying by the slab inverse on the left preserves the bound. The same
holds for `N_3H` and its derivative."

The derivative is taken in the integrated form: the change between `0`
and `ε`. With `R` the restricted column stiffness, the excess is
`E=RΣ_N-1=R(Σ_N-Σ_n|)-X`, `X` the crossing convolution, the inverse gap is
`H_N-R=-EH_N`, and the product gap is
`(N₃H)_N-(N₃H)_n|=(N₃)_{gap}H_N+(N₃)_n|·H_{gap}-Y`. Each factor changes by
`ε` times a banded or an end-bounded matrix (`eps_banded`,
`slab_column_quartic_lip`), so every gap changes by `ε` times an
end-bounded matrix.
-/

namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]
variable {ν g : ℝ} (hν : 0<ν) (hg : 0≤g)
local notation "a" => slabDecayRate ν g

/-! ### Linear algebra of the gaps -/

theorem restrict_sub {L N n : ℕ} (hLN : L+N≤n) (A B : Matrix (Site n M) (Site n M) ℝ) :
    restrict hLN (A-B)=restrict hLN A-restrict hLN B := by
  ext i k; rfl

theorem restrict_one {L N n : ℕ} (hLN : L+N≤n) :
    restrict hLN (1 : Matrix (Site n M) (Site n M) ℝ)=1 := by
  ext i k
  simp only [restrict,Matrix.of_apply,Matrix.one_apply]
  exact if_congr (slabSite_injective hLN).eq_iff rfl rfl

theorem crossing_diff {L N n : ℕ} (hLN : L+N≤n) (A₁ A₀ B₁ B₀ : Matrix (Site n M) (Site n M) ℝ) :
    crossing hLN A₁ B₁-crossing hLN A₀ B₀=crossing hLN (A₁-A₀) B₁+crossing hLN A₀ (B₁-B₀) := by
  ext i k
  simp only [crossing,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,sub_mul,mul_sub,
    sum_sub_distrib]
  ring

theorem prod_diff {ι : Type*} [Fintype ι] (A₁ A₀ B₁ B₀ : Matrix ι ι ℝ) :
    A₁*B₁-A₀*B₀=(A₁-A₀)*B₁+A₀*(B₁-B₀) := by
  rw [Matrix.sub_mul,Matrix.mul_sub]; abel

/-- The covariance gap `Σ_N-Σ_n|`. -/
def gapC {L N n : ℕ} (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  SlabHeat3D.gibbsCov N M ν g ε-restrict hLN (SlabHeat3D.gibbsCov n M ν g ε)
/-- The `N₃` gap. -/
def gapN3 {L N n : ℕ} (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  SlabHeat3D.gibbsN3 N M ν g ε-restrict hLN (SlabHeat3D.gibbsN3 n M ν g ε)
/-- The stiffness gap `H_N-H_n|`. -/
def gapH {L N n : ℕ} (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  exactStiffness N M ν g ε-restrict hLN (exactStiffness n M ν g ε)
/-- The `N₃H` gap. -/
def gapNH {L N n : ℕ} (hLN : L+N≤n) (M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  n3Stiff N M ν g ε-restrict hLN (n3Stiff n M ν g ε)

section Ident
variable {ε : ℝ} (he : 0≤ε) {L N n : ℕ} (hLN : L+N≤n)

include hν hg he in
theorem excess_split : excess hLN M ν g ε=
    restrict hLN (exactStiffness n M ν g ε)*gapC hLN M ν g ε-
      crossing hLN (exactStiffness n M ν g ε) (SlabHeat3D.gibbsCov n M ν g ε) := by
  have u := gibbs_cov_unit (n:=n) (M:=M) hν hg he
  have one : exactStiffness n M ν g ε*SlabHeat3D.gibbsCov n M ν g ε=1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have r := restrict_mul hLN (exactStiffness n M ν g ε) (SlabHeat3D.gibbsCov n M ν g ε)
  rw [one,restrict_one] at r
  unfold excess gapC
  change restrict hLN (exactStiffness n M ν g ε)*SlabHeat3D.gibbsCov N M ν g ε-1=_
  rw [Matrix.mul_sub]
  conv_lhs => rw [r]
  abel

include hν hg he in
theorem gapH_eq : gapH hLN M ν g ε=-(excess hLN M ν g ε*exactStiffness N M ν g ε) := by
  have u := gibbs_cov_unit (n:=N) (M:=M) hν hg he
  have one : SlabHeat3D.gibbsCov N M ν g ε*exactStiffness N M ν g ε=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  unfold excess gapH
  change _=-((restrict hLN (exactStiffness n M ν g ε)*SlabHeat3D.gibbsCov N M ν g ε-1)*
    exactStiffness N M ν g ε)
  rw [Matrix.sub_mul,Matrix.mul_assoc,one,Matrix.mul_one,Matrix.one_mul]; abel

theorem gapNH_eq : gapNH hLN M ν g ε=gapN3 hLN M ν g ε*exactStiffness N M ν g ε+
    restrict hLN (SlabHeat3D.gibbsN3 n M ν g ε)*gapH hLN M ν g ε-
      crossing hLN (SlabHeat3D.gibbsN3 n M ν g ε) (exactStiffness n M ν g ε) := by
  have r := restrict_mul hLN (SlabHeat3D.gibbsN3 n M ν g ε) (exactStiffness n M ν g ε)
  unfold gapNH gapN3 gapH n3Stiff
  rw [r,Matrix.sub_mul,Matrix.mul_sub]; abel
end Ident

/-! ### The gaps at fixed `ε` and their changes in `ε` -/

theorem exp_end_le {s t u d p : ℝ} (hd : 0≤d) (hp : 0≤p) (hs : u≤s) (ht : u≤t) :
    Real.exp (-s*d)*Real.exp (-t*p)≤Real.exp (-u*(d+p)) := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

include hν hg in
theorem mixConst_nonneg : 0≤2*mixConst ν g := by
  have := slab_green_bound_pos hν hg
  have := ursMomBound_ge ν
  have := (slab_decay_pos hν hg).le
  have C0 : 0≤ursConst ν g := by unfold ursConst ursSplitConst; positivity
  unfold mixConst; positivity

section Gaps
variable {L N n : ℕ} (hLN : L+N≤n)

include hν hg in
theorem gapC_end {ε : ℝ} (he : 0≤ε) : EndB (gapC hLN M ν g ε) (2*cutConst ν g) (a/6) := by
  intro i k
  have h2 := slab_column_two_point hν hg he (p:=1) odd_one (by norm_num) hLN i k
  rw [← cov_moment,← cov_moment,abs_sub_comm] at h2
  refine h2.trans ?_
  have e := exp_end_le (s:=a/3) (t:=a/6) (u:=a/6) (slab_distance_nonneg i k)
    (Nat.cast_nonneg (depth i)) (by linarith [slab_decay_pos hν hg]) le_rfl
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ e) (cc_nonneg hν hg)
  unfold depth; congr 1 <;> congr 1 <;> ring

include hν hg in
theorem gapN3_end {ε : ℝ} (he : 0≤ε) : EndB (gapN3 hLN M ν g ε) (2*cutConst ν g) (a/6) := by
  intro i k
  have h2 := slab_column_two_point hν hg he (p:=3) (by decide) (by norm_num) hLN i k
  rw [← n3_moment,← n3_moment,abs_sub_comm] at h2
  refine h2.trans ?_
  have e := exp_end_le (s:=a/3) (t:=a/6) (u:=a/6) (slab_distance_nonneg i k)
    (Nat.cast_nonneg (depth i)) (by linarith [slab_decay_pos hν hg]) le_rfl
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ e) (cc_nonneg hν hg)
  unfold depth; congr 1 <;> congr 1 <;> ring

include hν hg in
theorem gapC_lip {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) :
    EndB (gapC hLN M ν g ε-gapC hLN M ν g 0) (ε*(2*mixConst ν g)) (a/24) := by
  intro i k
  have h := slab_column_quartic_lip hν hg (p:=1) odd_one (by norm_num) hLN i k he
  have q (e : ℝ) : (gapC hLN M ν g e) i k=-quartGap hLN M ν g 1 i k e := by
    unfold quartGap gapC; rw [← cov_moment,← cov_moment]; simp [restrict]
  rw [Matrix.sub_apply,q,q,← neg_sub',abs_neg]
  refine h.trans ?_
  have e := exp_end_le (s:=a/12) (t:=a/24) (u:=a/24) (slab_distance_nonneg i k)
    (Nat.cast_nonneg (depth i)) (by linarith [slab_decay_pos hν hg]) le_rfl
  have m0 := mixConst_nonneg hν hg
  calc 2*mixConst ν g*Real.exp (-a*slabDistance i k/12)*
        Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24)*ε
      = ε*(2*mixConst ν g)*(Real.exp (-(a/12)*slabDistance i k)*Real.exp (-(a/24)*(depth i : ℝ))) := by
        unfold depth; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left e (mul_nonneg he.1 m0)

include hν hg in
theorem gapN3_lip {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) :
    EndB (gapN3 hLN M ν g ε-gapN3 hLN M ν g 0) (ε*(2*mixConst ν g)) (a/24) := by
  intro i k
  have h := slab_column_quartic_lip hν hg (p:=3) (by decide) (by norm_num) hLN i k he
  have q (e : ℝ) : (gapN3 hLN M ν g e) i k=-quartGap hLN M ν g 3 i k e := by
    unfold quartGap gapN3; rw [← n3_moment,← n3_moment]; simp [restrict]
  rw [Matrix.sub_apply,q,q,← neg_sub',abs_neg]
  refine h.trans ?_
  have e := exp_end_le (s:=a/12) (t:=a/24) (u:=a/24) (slab_distance_nonneg i k)
    (Nat.cast_nonneg (depth i)) (by linarith [slab_decay_pos hν hg]) le_rfl
  have m0 := mixConst_nonneg hν hg
  calc 2*mixConst ν g*Real.exp (-a*slabDistance i k/12)*
        Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/24)*ε
      = ε*(2*mixConst ν g)*(Real.exp (-(a/12)*slabDistance i k)*Real.exp (-(a/24)*(depth i : ℝ))) := by
        unfold depth; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left e (mul_nonneg he.1 m0)

include hν hg in
theorem excess_end {ε : ℝ} (he : 0≤ε) (hsm : ε*n3W ν g≤1/2) :
    EndB (excess hLN M ν g ε) (excessConst ν g) (a/6) := by
  intro i k
  refine (excess_bound hν hg he hLN hsm i k).trans (le_of_eq ?_)
  congr 2; ring

include hν hg in
theorem gapH_end {ε : ℝ} (he : 0≤ε) (hsm : ε*n3W ν g≤1/2) :
    EndB (gapH hLN M ν g ε) (inverseConst ν g) (a/12) := by
  intro i k
  have h := slab_column_inverse hν hg he hLN hsm i k
  refine h.trans ?_
  have e := exp_end_le (s:=a/12) (t:=a/6) (u:=a/12) (slab_distance_nonneg i k)
    (Nat.cast_nonneg (depth i)) le_rfl (by linarith [slab_decay_pos hν hg])
  have I0 : 0 ≤ inverseConst ν g := by
    have := excessConst_nonneg hν hg; have := stiffW_nonneg hν hg; unfold inverseConst geomQ
    have := slab_decay_pos hν hg; positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ e) I0
  congr 1 <;> congr 1 <;> ring
end Gaps

theorem EndB.neg {n : ℕ} {A : Matrix (Site n M) (Site n M) ℝ} {C r : ℝ} (h : EndB A C r) : EndB (-A) C r :=
  fun i k => by rw [Matrix.neg_apply,abs_neg]; exact h i k

/-! ### The changes in `ε` -/

include hν hg in
/-- **The excess changes by `ε` times an end-bounded matrix.** -/
theorem excess_lip_unif : ∃ c,0≤c ∧ ∀ (M : ℕ) [NeZero M],∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (excess hLN M ν g ε-excess hLN M ν g 0) (ε*c) (a/96) := by
  have a0 := slab_decay_pos hν hg
  have cE := epsConst_nonneg hν hg
  have S0 := stiffW_nonneg hν hg
  have C0 := cc_nonneg hν hg
  have m0 := mixConst_nonneg hν hg
  have G0 : 0≤slabGreenBound ν g+1 := by have := slab_green_bound_pos hν hg; linarith
  have Q3 : 0≤geomQ (a/24/3) := by unfold geomQ; positivity
  have Q2 : 0≤geomQ (a/24/2) := by unfold geomQ; positivity
  refine ⟨epsConst ν g*(2*cutConst ν g)*geomQ (a/24/3)+2*stiffW ν g*(2*mixConst ν g)*geomQ (a/24/3)+
    (epsConst ν g*(slabGreenBound ν g+1)*geomQ (a/24/2)+2*stiffW ν g*epsConst ν g*geomQ (a/24/2)),
    by positivity,fun M _ {L N n} hLN {ε} he hsm => ?_⟩
  have he0 := he.1
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  obtain ⟨bC,-,bH⟩ := eps_banded (n:=n) (M:=M) hν hg he0 hsm
  have r0 : 0<a/24 := by positivity
  have eC : 0≤ε*epsConst ν g := mul_nonneg he0 cE
  have e : excess hLN M ν g ε-excess hLN M ν g 0=
      (restrict hLN (exactStiffness n M ν g ε)*gapC hLN M ν g ε-
        restrict hLN (exactStiffness n M ν g 0)*gapC hLN M ν g 0)-
      (crossing hLN (exactStiffness n M ν g ε) (SlabHeat3D.gibbsCov n M ν g ε)-
        crossing hLN (exactStiffness n M ν g 0) (SlabHeat3D.gibbsCov n M ν g 0)) := by
    rw [excess_split hν hg he0 hLN,excess_split hν hg le_rfl hLN]; abel
  rw [e,prod_diff,crossing_diff,← restrict_sub]
  have t1 := ((bH.restrict hLN).mono le_rfl (by linarith)).mul_end
    ((gapC_end hν hg hLN he0).mono le_rfl r0.le (by linarith)) r0 eC C0
  have t2 := (((banded_stiff (n:=n) (M:=M) hν hg 0 le_rfl hs0).restrict hLN).mono le_rfl (by linarith)).mul_end
    (gapC_lip hν hg hLN he) r0 (by positivity) (mul_nonneg he0 m0)
  have t3 := crossing_end hLN (bH.mono le_rfl (by linarith))
    ((banded_cov (n:=n) (M:=M) hν hg ε he0).mono le_rfl (by linarith)) r0 eC G0
  have t4 := crossing_end hLN ((banded_stiff (n:=n) (M:=M) hν hg 0 le_rfl hs0).mono le_rfl (by linarith))
    (bC.mono le_rfl (by linarith)) r0 (by positivity) eC
  refine (((t1.add t2).mono le_rfl (by positivity) (by linarith)).sub (t3.add t4)).mono
    (le_of_eq (by ring)) (by positivity) (le_of_eq (by ring))

include hν hg in
theorem excess_lip : ∃ c,0≤c ∧ ∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (excess hLN M ν g ε-excess hLN M ν g 0) (ε*c) (a/96) := by
  obtain ⟨c,c0,h⟩ := excess_lip_unif hν hg
  exact ⟨c,c0,h M⟩

include hν hg in
/-- **The inverse gap changes by `ε` times an end-bounded matrix.** -/
theorem gapH_lip_unif : ∃ c,0≤c ∧ ∀ (M : ℕ) [NeZero M],∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (gapH hLN M ν g ε-gapH hLN M ν g 0) (ε*c) (a/192) := by
  obtain ⟨c1,c10,h1⟩ := excess_lip_unif hν hg
  have a0 := slab_decay_pos hν hg
  have cE := epsConst_nonneg hν hg
  have S0 := stiffW_nonneg hν hg
  have X0 := excessConst_nonneg hν hg
  have Q : 0≤geomQ (a/96/2) := by unfold geomQ; positivity
  refine ⟨c1*(2*stiffW ν g)*geomQ (a/96/2)+excessConst ν g*epsConst ν g*geomQ (a/96/2),
    by positivity,fun M _ {L N n} hLN {ε} he hsm => ?_⟩
  have he0 := he.1
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  obtain ⟨-,-,bH⟩ := eps_banded (n:=N) (M:=M) hν hg he0 hsm
  have r0 : 0<a/96 := by positivity
  have e : gapH hLN M ν g ε-gapH hLN M ν g 0=
      -(excess hLN M ν g ε*exactStiffness N M ν g ε-excess hLN M ν g 0*exactStiffness N M ν g 0) := by
    rw [gapH_eq hν hg he0 hLN,gapH_eq hν hg le_rfl hLN]; abel
  rw [e,prod_diff]
  have t1 := (h1 M hLN he hsm).mul_banded ((banded_stiff (n:=N) (M:=M) hν hg ε he0 hsm).mono le_rfl (by linarith)) r0
    (mul_nonneg he0 c10) (by positivity)
  have t2 := ((excess_end hν hg hLN le_rfl hs0).mono le_rfl r0.le (by linarith)).mul_banded
    (bH.mono le_rfl (by linarith)) r0 X0 (mul_nonneg he0 cE)
  exact (t1.add t2).neg.mono (le_of_eq (by ring)) (by positivity) (le_of_eq (by ring))

include hν hg in
theorem gapH_lip : ∃ c,0≤c ∧ ∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (gapH hLN M ν g ε-gapH hLN M ν g 0) (ε*c) (a/192) := by
  obtain ⟨c,c0,h⟩ := gapH_lip_unif hν hg
  exact ⟨c,c0,h M⟩

include hν hg in
/-- **The `N₃H` gap changes by `ε` times an end-bounded matrix.** -/
theorem gapNH_lip_unif : ∃ c,0≤c ∧ ∀ (M : ℕ) [NeZero M],∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (gapNH hLN M ν g ε-gapNH hLN M ν g 0) (ε*c) (a/768) := by
  obtain ⟨c2,c20,h2⟩ := gapH_lip_unif hν hg
  have a0 := slab_decay_pos hν hg
  have cE := epsConst_nonneg hν hg
  have S0 := stiffW_nonneg hν hg
  have C0 := cc_nonneg hν hg
  have m0 := mixConst_nonneg hν hg
  have I0 : 0 ≤ inverseConst ν g := by
    have := excessConst_nonneg hν hg; unfold inverseConst geomQ; positivity
  have G0 : 0≤slabGreenBound ν g+1 := by have := slab_green_bound_pos hν hg; linarith
  have N0 : 0≤3/ν^2*(slabGreenBound ν g+1) := by positivity
  set ρ := a/192 with hρ
  have r0 : 0<ρ := by positivity
  have Q2 : 0≤geomQ (ρ/2) := by unfold geomQ; positivity
  have Q3 : 0≤geomQ (ρ/3) := by unfold geomQ; positivity
  refine ⟨2*mixConst ν g*(2*stiffW ν g)*geomQ (ρ/2)+2*cutConst ν g*epsConst ν g*geomQ (ρ/2)+
    (epsConst ν g*inverseConst ν g*geomQ (ρ/3)+3/ν^2*(slabGreenBound ν g+1)*c2*geomQ (ρ/3))+
    (epsConst ν g*(2*stiffW ν g)*geomQ (ρ/2)+3/ν^2*(slabGreenBound ν g+1)*epsConst ν g*geomQ (ρ/2)),
    by positivity,fun M _ {L N n} hLN {ε} he hsm => ?_⟩
  have he0 := he.1
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  obtain ⟨-,-,bHN⟩ := eps_banded (n:=N) (M:=M) hν hg he0 hsm
  obtain ⟨-,bN,bH⟩ := eps_banded (n:=n) (M:=M) hν hg he0 hsm
  have eC : 0≤ε*epsConst ν g := mul_nonneg he0 cE
  have e : gapNH hLN M ν g ε-gapNH hLN M ν g 0=
      (gapN3 hLN M ν g ε*exactStiffness N M ν g ε-gapN3 hLN M ν g 0*exactStiffness N M ν g 0)+
      (restrict hLN (SlabHeat3D.gibbsN3 n M ν g ε)*gapH hLN M ν g ε-
        restrict hLN (SlabHeat3D.gibbsN3 n M ν g 0)*gapH hLN M ν g 0)-
      (crossing hLN (SlabHeat3D.gibbsN3 n M ν g ε) (exactStiffness n M ν g ε)-
        crossing hLN (SlabHeat3D.gibbsN3 n M ν g 0) (exactStiffness n M ν g 0)) := by
    rw [gapNH_eq hLN,gapNH_eq hLN]; abel
  rw [e,prod_diff,prod_diff,crossing_diff,← restrict_sub]
  have t1 := ((gapN3_lip hν hg hLN he).mono le_rfl r0.le (by linarith)).mul_banded
    ((banded_stiff (n:=N) (M:=M) hν hg ε he0 hsm).mono le_rfl (by linarith)) r0 (mul_nonneg he0 m0) (by positivity)
  have t2 := ((gapN3_end hν hg hLN le_rfl).mono le_rfl r0.le (by linarith)).mul_banded
    (bHN.mono le_rfl (by linarith)) r0 C0 eC
  have t3 := ((bN.restrict hLN).mono le_rfl (by linarith)).mul_end
    ((gapH_end hν hg hLN he0 hsm).mono le_rfl r0.le (by linarith)) r0 eC I0
  have t4 := (((banded_n3 (n:=n) (M:=M) hν hg 0 le_rfl).restrict hLN).mono le_rfl (by linarith)).mul_end
    (h2 M hLN he hsm) r0 N0 (mul_nonneg he0 c20)
  have t5 := crossing_end hLN (bN.mono le_rfl (by linarith))
    ((banded_stiff (n:=n) (M:=M) hν hg ε he0 hsm).mono le_rfl (by linarith)) r0 eC (by positivity)
  have t6 := crossing_end hLN ((banded_n3 (n:=n) (M:=M) hν hg 0 le_rfl).mono le_rfl (by linarith))
    (bH.mono le_rfl (by linarith)) r0 N0 eC
  have u1 := (t1.add t2).mono le_rfl (by positivity) (by linarith : ρ/4≤ρ/2)
  have u2 := (t3.add t4).mono le_rfl (by positivity) (by linarith : ρ/4≤ρ/3)
  exact ((u1.add u2).sub (t5.add t6)).mono (le_of_eq (by ring)) (by positivity) (le_of_eq (by ring))

include hν hg in
theorem gapNH_lip : ∃ c,0≤c ∧ ∀ {L N n : ℕ} (hLN : L+N≤n) {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndB (gapNH hLN M ν g ε-gapNH hLN M ν g 0) (ε*c) (a/768) := by
  obtain ⟨c,c0,h⟩ := gapNH_lip_unif hν hg
  exact ⟨c,c0,h M⟩

/-- The family of `ε`-changes `n ↦ (N₃H)_n(ε)-(N₃H)_n(0)`. -/
def dn3Fam (M : ℕ) [NeZero M] (ν g ε : ℝ) : SiteFamily M :=
  fun n => n3Stiff n M ν g ε-n3Stiff n M ν g 0

include hν hg in
/-- **The `ε`-change of `N₃H` is end-comparable with an `ε` factor.** -/
theorem dn3Fam_comparable_unif : ∃ c,0≤c ∧ ∀ (M : ℕ) [NeZero M],∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndComparable (dn3Fam M ν g ε) (ε*c) (a/768) (a/768) := by
  obtain ⟨c,c0,h⟩ := gapNH_lip_unif hν hg
  refine ⟨c,c0,fun M _ {ε} he hsm {L N n} hLN i k => ?_⟩
  have t := h M hLN he hsm i k
  have e : (gapNH hLN M ν g ε-gapNH hLN M ν g 0) i k=
      dn3Fam M ν g ε N i k-dn3Fam M ν g ε n (slabSite hLN i) (slabSite hLN k) := by
    simp only [gapNH,dn3Fam,restrict,Matrix.sub_apply,Matrix.of_apply]; ring
  rw [e] at t
  refine t.trans (le_of_eq ?_)
  have x : Real.exp (-(a/768)*(slabDistance i k+(depth i : ℝ)))=
      Real.exp (-(a/768)*slabDistance i k)*Real.exp (-(a/768)*(depth i : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [x]; ring

include hν hg in
theorem dn3Fam_comparable : ∃ c,0≤c ∧ ∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    EndComparable (dn3Fam M ν g ε) (ε*c) (a/768) (a/768) := by
  obtain ⟨c,c0,h⟩ := dn3Fam_comparable_unif hν hg
  exact ⟨c,c0,h M⟩

end
end SlabHeat3D.Bonded
