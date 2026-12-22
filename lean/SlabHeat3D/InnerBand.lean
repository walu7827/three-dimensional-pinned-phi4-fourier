import SlabHeat3D.FibreOutput
import SlabHeat3D.StSymbolInverse
import SlabHeat3D.Bonded.StSpecH
import Mathlib.LinearAlgebra.Lagrange

/-! # M3, Lemma le:inner-band

"Use on each leg the multiplier `ψ(H-a_⊥)` with `a_⊥=7-2cos k₂-2cos k₃`.
[...] Since no factor `n` is present, polynomial approximation, `H-K=O(ε)`
and the face band statement of Lemma le:fibre replace it by the bare
periodic multiplier."

`a_⊥` is the transverse part `perpOp` of the bare stiffness: the periodic
bare stiffness minus `perpOp` is minus the normal periodic adjacency, whose
symbol is `-2cos k₁`. -/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix Fin.CommRing
open scoped Real Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator Interval
  MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-! ### Functional calculus of real symmetric matrices -/

section fcalc
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral bound of `spectral205` for any symmetric matrix. -/
theorem spectral_sa {A : Matrix ι ι ℝ} (ha : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {δ : ℝ} (hd : 0 ≤ δ)
    (b : ∀ x ∈ spectrum ℝ A,|f x|≤δ) : ‖cfc f A‖≤δ := by
  let Z := cfc f A
  have ht : Zᵀ=Z := by
    have h : IsSelfAdjoint Z := by unfold Z; cfc_tac
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq
  have h : Z*Z≤algebraMap ℝ (Matrix ι ι ℝ) (δ^2) := by
    unfold Z
    rw [←cfc_mul f f A hf hf]
    apply (cfc_le_algebraMap_iff _ _ A (hf.mul hf) ha).mpr
    intro x hx
    rw [←sq]
    exact sq_le_sq.mpr ((b x hx).trans (le_abs_self _))
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro y
  have q := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y.ofLp
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Algebra.algebraMap_eq_smul_one,
    smul_mulVec,one_mulVec,dotProduct_smul,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,ht] at q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ofLp_toEuclideanCLM]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [sq,dotProduct] at q ⊢
  exact q

theorem spectrum_icc [Nonempty ι] (A : Matrix ι ι ℝ) : spectrum ℝ A ⊆ Icc (-‖A‖) ‖A‖ := by
  intro x hx
  have := spectrum.subset_closedBall_norm A hx
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at this
  exact this

/-- **Polynomial approximation**, uniformly over symmetric matrices of norm at most `R`. -/
theorem poly_sa {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∃ P : Polynomial ℝ,∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Matrix κ κ ℝ),
      IsSelfAdjoint A → ‖A‖ ≤ R → ‖cfc f A-Polynomial.aeval A P‖≤δ := by
  obtain ⟨P,h⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn δ hd
  refine ⟨P,fun κ _ _ _ A ha hR => ?_⟩
  have q : spectrum ℝ A ⊆ Icc (-R) R := fun x hx => by
    have := spectrum_icc A hx; exact ⟨by linarith [this.1],this.2.trans hR⟩
  rw [←cfc_polynomial P _ ha,←cfc_sub _ _ _ hf.continuousOn P.continuous.continuousOn]
  refine spectral_sa ha (hf.continuousOn.sub P.continuous.continuousOn) hd.le fun x hx => ?_
  rw [abs_sub_comm]
  exact (h x (q hx)).le

theorem cs_ring : complexStiffness (A : Matrix ι ι ℝ)=(Algebra.ofId ℝ ℂ).mapMatrix A := by
  ext i j; simp [complexStiffness]

theorem pow_eigen {B : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℂ} (h : B *ᵥ v=c • v) (m : ℕ) :
    B^m *ᵥ v=c^m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,←mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ,mul_comm]

/-- **A real symmetric matrix acts through `f` on its complex eigenvectors.** -/
theorem cfc_eigen {A : Matrix ι ι ℝ} (ha : IsSelfAdjoint A) (f : ℝ → ℝ) {v : ι → ℂ} {l : ℝ}
    (hv : complexStiffness A *ᵥ v=(l:ℂ) • v) : complexStiffness (cfc f A) *ᵥ v=(f l:ℂ) • v := by
  have fin : (spectrum ℝ A).Finite := finite_real_spectrum
  set s := insert l fin.toFinset
  set P := Lagrange.interpolate s id f
  have hP (x : ℝ) (hx : x ∈ s) : P.eval x=f x :=
    Lagrange.eval_interpolate_at_node (v:=id) f (Set.injOn_id _) hx
  have e1 : cfc f A=Polynomial.aeval A P := by
    rw [←cfc_polynomial P A ha]
    exact cfc_congr fun x hx => (hP x (Finset.mem_insert_of_mem (fin.mem_toFinset.2 hx))).symm
  rw [e1,←hP l (Finset.mem_insert_self _ _),cs_ring,←Polynomial.aeval_algHom_apply,
    Polynomial.aeval_eq_sum_range,Polynomial.eval_eq_sum_range,sum_mulVec,Complex.ofReal_sum,sum_smul]
  rw [cs_ring] at hv
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,pow_eigen hv,Complex.ofReal_mul,SemigroupAction.mul_smul,Complex.ofReal_pow]
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Complex.real_smul]

end fcalc

/-! ### The transverse part of the bare stiffness -/

section perp
variable {n M : ℕ} [NeZero M]

/-- Nearest neighbours in the normal direction, periodically. -/
def normalAdj (n M : ℕ) [NeZero M] : Matrix (Site n M) (Site n M) ℝ := fun x y =>
  (if y=x+normalUnit n M then 1 else 0)+(if y=x-normalUnit n M then 1 else 0)

/-- **The transverse part** `a_⊥=ν²+2+Σ_{i=2,3}(2-2cos k_i)` of the bare stiffness. -/
def perpOp (ν : ℝ) (n M : ℕ) [NeZero M] : Matrix (Site n M) (Site n M) ℝ :=
  barePeriodic ν n M+normalAdj n M

theorem bare_sub_perp (ν : ℝ) : barePeriodic ν n M-perpOp ν n M=-normalAdj n M := by
  unfold perpOp; abel

theorem normalAdj_symm : (normalAdj n M)ᵀ=normalAdj n M := by
  ext x y
  simp only [transpose_apply,normalAdj]
  have h1 : (x=y+normalUnit n M) ↔ (y=x-normalUnit n M) := by
    constructor <;> intro h <;> subst h <;> abel
  have h2 : (x=y-normalUnit n M) ↔ (y=x+normalUnit n M) := by
    constructor <;> intro h <;> subst h <;> abel
  rw [add_comm]; simp only [h1,h2]

theorem normalAdj_rows (x : Site n M) : ∑ y,|normalAdj n M x y| = 2 := by
  have e (y : Site n M) : |normalAdj n M x y|=normalAdj n M x y := abs_of_nonneg (by
    unfold normalAdj; split_ifs <;> norm_num)
  rw [sum_congr rfl fun y _ => e y]
  simp only [normalAdj,sum_add_distrib,sum_ite_eq']; norm_num

theorem normalAdj_norm : ‖normalAdj n M‖ ≤ 2 := by
  refine op192 (by norm_num) (absolute_rows_operator _ (by norm_num) (fun i => (normalAdj_rows i).le)
    fun j => ?_)
  have := normalAdj_rows (n:=n) (M:=M) j
  rw [← this]; refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [← transpose_apply (normalAdj n M) j i,normalAdj_symm]

theorem bare_symm (hν : 0<ν) : (barePeriodic ν n M)ᵀ=barePeriodic ν n M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_periodic_positive (n:=n) (M:=M) hν).isHermitian.eq

theorem perp_symm (hν : 0<ν) : (perpOp ν n M)ᵀ=perpOp ν n M := by
  rw [perpOp,transpose_add,bare_symm hν,normalAdj_symm]

theorem normalAdj_act (v : Site n M → ℂ) (x : Site n M) :
    (complexStiffness (normalAdj n M) *ᵥ v) x=v (x+normalUnit n M)+v (x-normalUnit n M) := by
  change ∑ y,(complexStiffness (normalAdj n M) x y)*v y=_
  simp only [complexStiffness,map_apply,normalAdj,Complex.ofRealHom_eq_coe,Complex.ofReal_add,
    apply_ite (fun r : ℝ => (r:ℂ)),Complex.ofReal_one,Complex.ofReal_zero,add_mul,ite_mul,one_mul,
    zero_mul,sum_add_distrib,sum_ite_eq']
  simp only [Finset.mem_univ,if_true]

theorem normalAdj_char (k : SlabGrid n M) :
    complexStiffness (normalAdj n M) *ᵥ slabChar k=
      ((2*(fourier 1 (gridAngle k.1)).re:ℝ):ℂ) • slabChar k := by
  have a : slabChar k (-(normalUnit n M))=fourier 1 (gridAngle k.1) := by
    rw [←grid_character]
    simp [slabChar,normalUnit,faceCharacter]
  have c := slab_char_conj k (-(normalUnit n M))
  rw [a,neg_neg] at c
  funext x
  rw [normalAdj_act,sub_eq_add_neg,slab_char_add,slab_char_add,a,← c,Pi.smul_apply,smul_eq_mul]
  have t := Complex.add_conj (fourier 1 (gridAngle k.1))
  push_cast at t ⊢
  linear_combination (slabChar k x)*t

/-- The bare periodic stiffness minus `a_⊥` has the symbol `-2cos k₁`. -/
theorem bare_perp_char (ν : ℝ) (k : SlabGrid n M) :
    complexStiffness (barePeriodic ν n M-perpOp ν n M) *ᵥ slabChar k=
      ((-2*(fourier 1 (gridAngle k.1)).re:ℝ):ℂ) • slabChar k := by
  rw [bare_sub_perp]
  have : complexStiffness (-normalAdj n M)=-complexStiffness (normalAdj n M) := by
    ext i j; simp [complexStiffness]
  rw [this,neg_mulVec,normalAdj_char]
  push_cast; rw [← neg_smul]; congr 1; ring

/-- The stencil of `a_⊥`: no normal bonds. -/
theorem perp_stencil (ν : ℝ) (v : Site n M → ℂ) (x : Site n M) :
    (complexStiffness (perpOp ν n M) *ᵥ v) x=
      ((ν:ℂ)^2+2)*v x+(cycleAction (yUnit n M) v x+cycleAction (zUnit n M) v x) := by
  have e : complexStiffness (perpOp ν n M)=complexStiffness (barePeriodic ν n M)+
      complexStiffness (normalAdj n M) := by
    ext i j; simp [complexStiffness,perpOp]
  rw [e,add_mulVec,Pi.add_apply,bare_stencil,normalAdj_act]
  unfold cycleAction; ring

theorem perp_off (ν : ℝ) (i j : Site n M) (h : i.1≠j.1) : perpOp ν n M i j=0 := by
  have st := perp_stencil ν (Pi.single j 1) i
  have l : (complexStiffness (perpOp ν n M) *ᵥ Pi.single j 1) i=(perpOp ν n M i j:ℂ) := by
    rw [mulVec_single_one]; simp [complexStiffness]
  have z (w : Site n M) (hw : w.1=i.1) : (Pi.single j (1:ℂ) : Site n M → ℂ) w=0 :=
    Pi.single_eq_of_ne (fun e => h (by rw [← hw,e])) _
  rw [l] at st
  unfold cycleAction at st
  rw [z i rfl,z (i+yUnit n M) (by simp [yUnit]),z (i-yUnit n M) (by simp [yUnit]),
    z (i+zUnit n M) (by simp [zUnit]),z (i-zUnit n M) (by simp [zUnit])] at st
  have : ((perpOp ν n M i j : ℝ) : ℂ)=0 := by rw [st]; ring
  exact_mod_cast this

theorem perp_match (ν : ℝ) : Match205 depth205 depth205 0 (perpOp ν n M) (perpOp ν n M) := by
  refine ⟨fun i j q => ?_,fun _ _ _ => rfl⟩
  have : i.1≠j.1 := by
    intro e; unfold depth205 at q; rw [e] at q; omega
  exact ⟨perp_off ν i j this,perp_off ν i j this⟩

theorem perp_norm (hν : 0<ν) : ‖perpOp ν n M‖ ≤ forwardCost ν 1^2+6 := by
  have b := stiff_norm205 (bare_periodic_positive (n:=n) (M:=M) hν) (bare_spectrum205 hν)
  have a := normalAdj_norm (n:=n) (M:=M)
  calc ‖perpOp ν n M‖ ≤ ‖barePeriodic ν n M‖+‖normalAdj n M‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem perp_herm (hν : 0<ν) : (perpOp ν n M).IsHermitian := by
  unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial,perp_symm hν]

end perp

/-! ### `H-K=O(ε)`: the exact stiffness against the Hartree one -/

section exact
variable {n M : ℕ} [NeZero M]

theorem exact_symm (ν g ε : ℝ) : (exactStiffness n M ν g ε)ᵀ=exactStiffness n M ν g ε := by
  unfold exactStiffness; rw [Matrix.transpose_nonsing_inv]; congr 1
  ext i j; simp only [transpose_apply,gibbsCov,positionMoment,pow_one]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-- Schur: a symmetric matrix is bounded by its absolute row sums. -/
theorem schur_sym {X : Matrix (Site n M) (Site n M) ℝ} (hX : Xᵀ=X) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i,(∑ j,|X i j|) ≤ d) : ‖X‖ ≤ d := by
  refine op192 hd (absolute_rows_operator _ hd h fun j => ?_)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h j)
  rw [← transpose_apply X j i,hX]

theorem exact_open_norm {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hsm : ε*n3W ν 1 ≤ 1/2) :
    ‖exactStiffness n M ν 1 ε-hartreeMatrix ν 1 0 (0 : Field n M)‖ ≤ 2*ε*n3W ν 1*stiffW ν 1 := by
  have n30 : 0 ≤ n3W ν 1 := by unfold n3W; have := slab_green_bound_pos (ν:=ν) (g:=1) hν zero_le_one; positivity
  have s0 : 0 ≤ stiffW ν 1 := by unfold stiffW; positivity
  have ha : 0 ≤ slabDecayRate ν 1 := (slab_decay_pos hν zero_le_one).le
  refine schur_sym ?_ (by positivity) fun i => ?_
  · rw [transpose_sub,exact_symm]
    simp only [hartreeMatrix,transpose_add,diagonal_transpose,transpose_smul,transpose_mul,transpose_transpose]
  · refine le_trans ?_ (exact_stiffness_banded hν zero_le_one he hsm i).2
    unfold absRow
    refine sum_le_sum fun j _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg ha (by unfold slabDistance; positivity)

/-- `‖Xᵐ-Yᵐ‖ ≤ mRᵐ⁻¹‖X-Y‖`. -/
theorem pow_sub_norm {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {R : ℝ} (R0 : 0 ≤ R)
    {X Y : Matrix κ κ ℝ} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (m : ℕ) :
    ‖X^m-Y^m‖ ≤ m*R^(m-1)*‖X-Y‖ := by
  have pw (Z : Matrix κ κ ℝ) (hZ : ‖Z‖ ≤ R) (k : ℕ) : ‖Z^k‖ ≤ R^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ]; exact (norm_mul_le _ _).trans (mul_le_mul ih hZ (norm_nonneg _) (by positivity))
  induction m with
  | zero => simp
  | succ m ih =>
    have e : X^(m+1)-Y^(m+1)=X^m*(X-Y)+(X^m-Y^m)*Y := by noncomm_ring
    rw [e]
    have a := (norm_mul_le (X^m) (X-Y)).trans (mul_le_mul_of_nonneg_right (pw X hX m) (norm_nonneg _))
    have b := (norm_mul_le (X^m-Y^m) Y).trans (mul_le_mul ih hY (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ?_
    rcases m with _|m
    · simp at b ⊢
    · have : R^m*R=R^(m+1) := (pow_succ R m).symm
      simp only [Nat.add_sub_cancel] at b ⊢
      push_cast at b ⊢
      have b' : ‖(X^(m+1)-Y^(m+1))*Y‖ ≤ ((m:ℝ)+1)*R^(m+1)*‖X-Y‖ := by
        rw [← this]; linarith [b,show ((m:ℝ)+1)*R^m*‖X-Y‖*R=((m:ℝ)+1)*(R^m*R)*‖X-Y‖ by ring]
      linarith

/-- Lipschitz constant of a polynomial on the ball of radius `R`. -/
def polyLip (P : Polynomial ℝ) (R : ℝ) : ℝ :=
  ∑ i ∈ range (P.natDegree+1),|P.coeff i| * (i*R^(i-1))

theorem polyLip_nonneg (P : Polynomial ℝ) {R : ℝ} (R0 : 0 ≤ R) : 0 ≤ polyLip P R :=
  sum_nonneg fun i _ => by positivity

theorem poly_lip {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (P : Polynomial ℝ) {R : ℝ}
    (R0 : 0 ≤ R) {X Y : Matrix κ κ ℝ} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) :
    ‖Polynomial.aeval X P-Polynomial.aeval Y P‖ ≤ polyLip P R*‖X-Y‖ := by
  rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,← sum_sub_distrib,polyLip,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_sub_norm R0 hX hY i) (abs_nonneg _)

/-- **`ψ(H-a_⊥)` and `ψ(H_*-a_⊥)` agree in norm as `ε→0`**, uniformly in the board. -/
theorem exact_hartree_fun {ν : ℝ} (hν : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {δ : ℝ} (hδ : 0<δ) :
    ∃ e>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),ε ≤ e →
      ‖cfc ψ (exactStiffness n M ν 1 ε-perpOp ν n M)-
        cfc ψ (physicalHartree n M hν zero_le_one a s-perpOp ν n M)‖ ≤ δ := by
  set F := forwardCost ν 1^2+4
  have F0 : 0 ≤ F := by positivity
  set R := 2*F+3
  have R0 : 0 ≤ R := by positivity
  obtain ⟨P,hP⟩ := poly_sa hψ R (by positivity : 0<δ/3)
  set Lp := polyLip P R
  have Lp0 : 0 ≤ Lp := polyLip_nonneg P R0
  have n30 : 0 ≤ n3W ν 1 := by unfold n3W; have := slab_green_bound_pos (ν:=ν) (g:=1) hν zero_le_one; positivity
  have s0 : 0 ≤ stiffW ν 1 := by unfold stiffW; positivity
  set D := 2*n3W ν 1*stiffW ν 1+3*(1/ν^2)
  have D0 : 0 ≤ D := by positivity
  set e := min (1/(2*(n3W ν 1+1))) (min (1/(D+1)) (δ/(3*(Lp+1)*(D+1))))
  have e0 : 0<e := by positivity
  refine ⟨e,e0,fun n M _ ε a s he => ?_⟩
  have e1 : ε ≤ 1/(2*(n3W ν 1+1)) := he.trans (min_le_left _ _)
  have e2 : ε ≤ 1/(D+1) := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ δ/(3*(Lp+1)*(D+1)) := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm : ε*n3W ν 1 ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at e1
    nlinarith
  set Hx := exactStiffness n M ν 1 ε
  set Kh := physicalHartree n M hν zero_le_one a s
  set O := hartreeMatrix ν 1 0 (0 : Field n M)
  have d1 := exact_open_norm (n:=n) (M:=M) hν a hsm
  have d2 : ‖Kh-O‖ ≤ 3*ε*(1/ν^2) := shift205 hν a s
  have dHK : ‖Hx-Kh‖ ≤ ε*D := by
    have : Hx-Kh=(Hx-O)-(Kh-O) := by abel
    rw [this]; refine (norm_sub_le _ _).trans ?_
    simp only [D]; nlinarith
  have εD : ε*D ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at e2; nlinarith
  have kn := stiff_norm205 (physical_Hartree_posDef hν zero_le_one a s) (open_spectrum205 (n:=n) (M:=M) hν a s)
  have pn := perp_norm (n:=n) (M:=M) hν
  have nK : ‖Kh-perpOp ν n M‖ ≤ R := (norm_sub_le _ _).trans (by simp only [R,F] at *; linarith)
  have nH : ‖Hx-perpOp ν n M‖ ≤ R := by
    have : ‖Hx‖ ≤ F+1 := by
      have := norm_le_norm_add_norm_sub Kh Hx
      rw [norm_sub_rev] at this; simp only [F] at *; linarith
    exact (norm_sub_le _ _).trans (by simp only [R,F] at *; linarith)
  have saH : IsSelfAdjoint (Hx-perpOp ν n M) := by
    have h1 : Hx.IsHermitian := by unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial,exact_symm]
    exact (h1.sub (perp_herm hν)).isSelfAdjoint
  have saK : IsSelfAdjoint (Kh-perpOp ν n M) :=
    ((physical_Hartree_posDef hν zero_le_one a s).isHermitian.sub (perp_herm hν)).isSelfAdjoint
  have p1 := hP _ _ saH nH
  have p2 := hP _ _ saK nK
  have p3 := poly_lip P R0 nH nK
  have dd : (Hx-perpOp ν n M)-(Kh-perpOp ν n M)=Hx-Kh := by abel
  rw [dd] at p3
  have p4 : Lp*‖Hx-Kh‖ ≤ δ/3 := by
    have q : Lp*‖Hx-Kh‖ ≤ (Lp+1)*(ε*D) :=
      mul_le_mul (by linarith) dHK (norm_nonneg _) (by positivity)
    have q2 : (Lp+1)*(ε*(D+1)) ≤ δ/3 := by
      rw [le_div_iff₀ (by positivity)] at e3
      nlinarith
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Lp+1) a]
  have e : cfc ψ (Hx-perpOp ν n M)-cfc ψ (Kh-perpOp ν n M)=
      (cfc ψ (Hx-perpOp ν n M)-Polynomial.aeval (Hx-perpOp ν n M) P)+
      (Polynomial.aeval (Hx-perpOp ν n M) P-Polynomial.aeval (Kh-perpOp ν n M) P)-
      (cfc ψ (Kh-perpOp ν n M)-Polynomial.aeval (Kh-perpOp ν n M) P) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

end exact

/-! ### From the open slab to the periodic board -/

/-- `X` on both the position and the momentum leg. -/
def liftJ {n M : ℕ} [NeZero M] (X : Matrix (Site n M) (Site n M) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := fromBlocks X 0 0 X

theorem liftJ_pick {n M : ℕ} [NeZero M] (X : Matrix (Site n M) (Site n M) ℝ) :
    (pick205 false)ᵀ*X*pick205 false+(pick205 true)ᵀ*X*pick205 true=liftJ X := by
  ext i j
  cases i <;> cases j <;>
    simp [liftJ,pick205,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

section sample
variable {ν R : ℝ}
set_option quotPrecheck false
local notation "W" => Sample205 ν R
local notation "L" => comap (fun u : W => u.ε) (𝓝 0)
local notation "dₛ" => fun u : W => @depth205 u.n u.M
local notation "dₚ" => fun u : W => @phaseDepth205 u.n u.M

theorem perp_approx : Approx205 L dₛ dₛ (fun u : W => perpOp ν u.n u.M) (fun u => perpOp ν u.n u.M) :=
  approx_exact205 (forwardCost ν 1^2+6) (by positivity) 0
    (Eventually.of_forall fun u => ⟨perp_match (n:=u.n) (M:=u.M) ν,perp_norm (n:=u.n) (M:=u.M) u.p,
      perp_norm (n:=u.n) (M:=u.M) u.p⟩)

/-- **`ψ(H-a_⊥)` on the open board and on the periodic one agree away
from the faces**, for continuous `ψ`. -/
theorem band_fun_approx {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Approx205 L dₛ dₛ
      (fun u : W => cfc ψ (physicalHartree u.n u.M u.p zero_le_one u.a u.s-perpOp ν u.n u.M))
      (fun u => cfc ψ (barePeriodic ν u.n u.M-perpOp ν u.n u.M)) := by
  have d : Approx205 L dₛ dₛ
      (fun u : W => physicalHartree u.n u.M u.p zero_le_one u.a u.s-perpOp ν u.n u.M)
      (fun u => barePeriodic ν u.n u.M-perpOp ν u.n u.M) := by
    have := (stiffness205 (ν:=ν) (R:=R)).add ((perp_approx (ν:=ν) (R:=R)).scale (fun _ => -1) 1 zero_le_one
      (fun _ => by norm_num))
    simpa only [neg_one_smul,← sub_eq_add_neg] using this
  apply approx_limit205
  intro δ hd
  obtain ⟨P,hP⟩ := poly_sa hψ (2*(forwardCost ν 1^2+4)+2) hd
  refine ⟨_,_,d.poly P,Eventually.of_forall fun u => ⟨hP _ _ ?_ ?_,hP _ _ ?_ ?_⟩⟩
  · exact ((physical_Hartree_posDef u.p zero_le_one u.a u.s).isHermitian.sub
      (perp_herm (n:=u.n) (M:=u.M) u.p)).isSelfAdjoint
  · have a := stiff_norm205 (physical_Hartree_posDef u.p zero_le_one u.a u.s) (open_spectrum205 (n:=u.n) (M:=u.M) u.p u.a u.s)
    have b := perp_norm (n:=u.n) (M:=u.M) u.p
    exact (norm_sub_le _ _).trans (by linarith)
  · exact ((bare_periodic_positive (n:=u.n) (M:=u.M) u.p).isHermitian.sub
      (perp_herm (n:=u.n) (M:=u.M) u.p)).isSelfAdjoint
  · have a := stiff_norm205 (bare_periodic_positive (n:=u.n) (M:=u.M) u.p) (bare_spectrum205 u.p)
    have b := perp_norm (n:=u.n) (M:=u.M) u.p
    exact (norm_sub_le _ _).trans (by linarith)

theorem lift_approx {X Y : ∀ u : W,Matrix (Site u.n u.M) (Site u.n u.M) ℝ} (h : Approx205 L dₛ dₛ X Y) :
    Approx205 L dₚ dₚ (fun u => liftJ (X u)) (fun u => liftJ (Y u)) := by
  have a := (((select205 (ν:=ν) (R:=R) false).tr.mul h).mul (select205 false))
  have b := (((select205 (ν:=ν) (R:=R) true).tr.mul h).mul (select205 true))
  simpa only [liftJ_pick] using a.add b

end sample

/-- **The multiplier moves from the open board to the periodic one** on
both legs of an approximate null quadratic, uniformly in the board. -/
theorem band_transfer {ν b : ℝ} (hν : 0<ν) (hb : 0<b) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {δ : ℝ} (hδ : 0<δ) :
    ∃ τ>0,∃ e>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      n₀≤n → ε≤e → hsN Y≤b → hsN (twoLeg (hartreeEnergyRoot n M hν zero_le_one a s) Y)≤τ →
      hsN ((liftJ (cfc ψ (physicalHartree n M hν zero_le_one a s-perpOp ν n M))-
        liftJ (cfc ψ (barePeriodic ν n M-perpOp ν n M)))*Y)<δ ∧
      hsN (Y*(liftJ (cfc ψ (physicalHartree n M hν zero_le_one a s-perpOp ν n M))-
        liftJ (cfc ψ (barePeriodic ν n M-perpOp ν n M)))ᵀ)<δ := by
  obtain ⟨τ,τ0,e,e0,n₀,h⟩ := transfer_null (R:=0) (b:=b) hν (lift_approx (band_fun_approx (ν:=ν) (R:=0) hψ)) hb hδ
  refine ⟨τ,τ0,e,e0,n₀,fun n M _ ε a s Y hn he hY hC => ?_⟩
  exact h ⟨n,M,inferInstance,ε,hν,a,s,0,⟨le_rfl,le_rfl⟩⟩ Y hn he hY hC

/-! ### The two-leg conjugation and the fibres -/

section conjugation
variable {n M : ℕ} [NeZero M]

theorem liftJ_norm (X : Matrix (Site n M) (Site n M) ℝ) : ‖liftJ X‖ ≤ 2*‖X‖ := by
  rw [← liftJ_pick]
  have b (c : Bool) : ‖(pick205 c : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)ᵀ*X*pick205 c‖ ≤ ‖X‖ := by
    have p1 := pick_norm205 (n:=n) (M:=M) c
    have p2 : ‖(pick205 c : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)ᵀ‖ ≤ 1 := by
      rw [transpose_norm192]; exact p1
    calc _ ≤ ‖(pick205 c : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)ᵀ*X‖*‖(pick205 c : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)‖ :=
          l2_opNorm_mul _ _
      _ ≤ (‖(pick205 c : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)ᵀ‖*‖X‖)*1 :=
          mul_le_mul (l2_opNorm_mul _ _) p1 (norm_nonneg _) (by positivity)
      _ ≤ (1*‖X‖)*1 := by gcongr
      _ = ‖X‖ := by ring
  exact (norm_add_le _ _).trans (by linarith [b false,b true])

theorem liftJ_sub (X Z : Matrix (Site n M) (Site n M) ℝ) : liftJ X-liftJ Z=liftJ (X-Z) := by
  ext i j
  cases i <;> cases j <;> simp [liftJ]

theorem lift_conj_blocks (X : Matrix (Site n M) (Site n M) ℝ) (Z : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    liftJ X*Z*(liftJ X)ᵀ=fromBlocks (X*Z.toBlocks₁₁*Xᵀ) (X*Z.toBlocks₁₂*Xᵀ) (X*Z.toBlocks₂₁*Xᵀ)
      (X*Z.toBlocks₂₂*Xᵀ) := by
  conv_lhs => rw [← fromBlocks_toBlocks Z]
  simp only [liftJ,fromBlocks_transpose,fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,
    transpose_zero]

theorem sym_conj (X : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    symPart (liftJ X*Y*(liftJ X)ᵀ)=X*symPart Y*Xᵀ := by
  simp only [symPart,lift_conj_blocks,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,Matrix.mul_smul,
    Matrix.smul_mul,mul_add,add_mul]

theorem rot_conj (X : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    rotPart (liftJ X*Y*(liftJ X)ᵀ)=X*rotPart Y*Xᵀ := by
  simp only [rotPart,lift_conj_blocks,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,Matrix.mul_smul,
    Matrix.smul_mul,mul_sub,sub_mul]

/-- The two-leg multiplier preserves the polarization split. -/
theorem opp_conj (X : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (liftJ X*Y*(liftJ X)ᵀ)=liftJ X*oppPart Y*(liftJ X)ᵀ := by
  rw [lift_conj_blocks (Z:=oppPart Y)]
  simp only [oppPart,sym_conj,rot_conj,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,neg_mul,mul_neg]

omit [NeZero M] in
theorem opp_sub' (A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (A-B)=oppPart A-oppPart B := by
  ext i j
  cases i <;> cases j <;>
    simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem mhat_dot (A : Matrix (Site n M) (Site n M) ℂ) (k q : SlabGrid n M) :
    mhat A k q=(slabChar k ᵥ* A) ⬝ᵥ slabChar q := by
  rw [mhat_eq]; unfold vecMul dotProduct
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun x _ => by ring

theorem mhat_two_leg (C A : Matrix (Site n M) (Site n M) ℂ) {k q : SlabGrid n M} {a c : ℂ}
    (hk : slabChar k ᵥ* C=a • slabChar k) (hq : Cᵀ *ᵥ slabChar q=c • slabChar q) :
    mhat (C*A*Cᵀ) k q=a*c*mhat A k q := by
  rw [mhat_dot,mhat_dot,← vecMul_vecMul,← vecMul_vecMul,hk,smul_vecMul,← dotProduct_mulVec,hq,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

theorem cstiff_mul (A B : Matrix (Site n M) (Site n M) ℝ) :
    complexStiffness (A*B)=complexStiffness A*complexStiffness B := Matrix.map_mul

theorem joinC_conj (X S R : Matrix (Site n M) (Site n M) ℝ) :
    joinC (X*S*Xᵀ) (X*R*Xᵀ)=complexStiffness X*joinC S R*(complexStiffness X)ᵀ := by
  have e (S R : Matrix (Site n M) (Site n M) ℝ) : joinC S R=complexStiffness S-Complex.I • complexStiffness R := by
    ext x y; simp [joinC,complexStiffness]
  have t : complexStiffness Xᵀ=(complexStiffness X)ᵀ := by ext x y; simp [complexStiffness]
  rw [e,e,cstiff_mul,cstiff_mul,cstiff_mul,cstiff_mul,t,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- **The periodic multiplier on the fibres**: `ψ(-2cos k₁)ψ(-2cos(p-k)₁)`. -/
theorem fib_band {ν : ℝ} (hν : 0<ν) (ψ : ℝ → ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (p k : SlabGrid n M) :
    fib (liftJ (cfc ψ (barePeriodic ν n M-perpOp ν n M))*Y*(liftJ (cfc ψ (barePeriodic ν n M-perpOp ν n M)))ᵀ) p k=
      (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*fib Y p k := by
  set Ψ := cfc ψ (barePeriodic ν n M-perpOp ν n M)
  have sa : IsSelfAdjoint (barePeriodic ν n M-perpOp ν n M) :=
    ((bare_periodic_positive hν).isHermitian.sub (perp_herm hν)).isSelfAdjoint
  have ts : Ψᵀ=Ψ := by
    have h : IsSelfAdjoint Ψ := by unfold Ψ; cfc_tac
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq
  have ct : (complexStiffness Ψ)ᵀ=complexStiffness Ψ := by
    ext x y; simp only [transpose_apply,complexStiffness,map_apply]; rw [← transpose_apply Ψ x y,ts]
  have ev (q : SlabGrid n M) : complexStiffness Ψ *ᵥ slabChar q=(ψ (-2*(fourier 1 (gridAngle q.1)).re):ℂ) • slabChar q :=
    cfc_eigen sa ψ (bare_perp_char ν q)
  have lk : slabChar k ᵥ* complexStiffness Ψ=(ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ) • slabChar k := by
    rw [← mulVec_transpose,ct,ev]
  have rq : (complexStiffness Ψ)ᵀ *ᵥ slabChar (p-k)=(ψ (-2*(fourier 1 (gridAngle (p-k).1)).re):ℂ) • slabChar (p-k) := by
    rw [ct,ev]
  simp only [fib,pol,sym_conj,rot_conj,joinC_conj]
  exact mhat_two_leg _ _ lk rq

end conjugation



/-- **Lemma le:inner-band, the replacement**: on an approximate null
quadratic `Y`, the band-limited fibres `ψ(-2cos k₁)ψ(-2cos(p-k)₁)f_p(k)` have,
up to `δ`, the norm of the opposite-polarization part of `Y` under the
multiplier `ψ(H-a_⊥)` of the exact stiffness on both legs. -/
theorem inner_band_replace {ν b : ℝ} (hν : 0<ν) (hb : 0<b) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {δ : ℝ}
    (hδ : 0<δ) :
    ∃ τ>0,∃ e>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      n₀ ≤ n → ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n M hν zero_le_one a s) Y) ≤ τ →
      4*(slabVolume n M)⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
          (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*
            fib Y p k)‖^2 ≤
        2*(hsN (liftJ (cfc ψ (exactStiffness n M ν 1 ε-perpOp ν n M))*oppPart Y*
          (liftJ (cfc ψ (exactStiffness n M ν 1 ε-perpOp ν n M)))ᵀ)+δ)^2 := by
  set F := forwardCost ν 1^2+4
  have F0 : 0 ≤ F := by positivity
  set R := 2*F+3
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn hψ.continuousOn
  set B := max C 0
  have B0 : 0 ≤ B := le_max_right _ _
  have bnd {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Matrix κ κ ℝ) (ha : IsSelfAdjoint A)
      (hA : ‖A‖ ≤ R) : ‖cfc ψ A‖ ≤ B :=
    spectral_sa ha hψ.continuousOn B0 fun x hx => by
      have q := spectrum_icc A hx
      have : x ∈ Icc (-R) R := ⟨by linarith [q.1],q.2.trans hA⟩
      exact ((hC x this).trans (le_max_left _ _))
  set δ₁ := min 1 (δ/(16*(B+2)*(b+1)))
  have δ10 : 0<δ₁ := lt_min one_pos (by positivity)
  set δ₂ := δ/(8*(B+2))
  have δ20 : 0<δ₂ := by positivity
  obtain ⟨e₁,e10,hx⟩ := exact_hartree_fun hν hψ δ10
  obtain ⟨τ,τ0,e₂,e20,n₀,ht⟩ := band_transfer hν hb hψ δ20
  refine ⟨τ,τ0,min e₁ e₂,lt_min e10 e20,n₀,fun n M _ ε a s Y hn he hY hC2 => ?_⟩
  have V0 := slab_volume_pos (n:=n) (M:=M)
  set Ψx := cfc ψ (exactStiffness n M ν 1 ε-perpOp ν n M)
  set Ψk := cfc ψ (physicalHartree n M hν zero_le_one a s-perpOp ν n M)
  set Ψp := cfc ψ (barePeriodic ν n M-perpOp ν n M)
  have pn := perp_norm (n:=n) (M:=M) hν
  have nk : ‖Ψk‖ ≤ B := by
    have := stiff_norm205 (physical_Hartree_posDef hν zero_le_one a s) (open_spectrum205 (n:=n) (M:=M) hν a s)
    exact bnd _ ((physical_Hartree_posDef hν zero_le_one a s).isHermitian.sub (perp_herm hν)).isSelfAdjoint
      ((norm_sub_le _ _).trans (by simp only [R,F] at *; linarith))
  have np : ‖Ψp‖ ≤ B := by
    have := stiff_norm205 (bare_periodic_positive (n:=n) (M:=M) hν) (bare_spectrum205 hν)
    exact bnd _ ((bare_periodic_positive hν).isHermitian.sub (perp_herm hν)).isSelfAdjoint
      ((norm_sub_le _ _).trans (by simp only [R,F] at *; linarith))
  have dx : ‖Ψx-Ψk‖ ≤ δ₁ := hx n M a s (he.trans (min_le_left _ _))
  have δ11 : δ₁ ≤ 1 := min_le_left _ _
  have δ12 : δ₁ ≤ δ/(16*(B+2)*(b+1)) := min_le_right _ _
  have nx : ‖Ψx‖ ≤ B+1 := by
    have := norm_le_norm_add_norm_sub Ψk Ψx
    rw [norm_sub_rev] at this; linarith
  obtain ⟨t1,t2⟩ := ht n M a s Y hn (he.trans (min_le_right _ _)) hY hC2
  set X1 := liftJ Ψx
  set X2 := liftJ Ψp
  set D1 := liftJ (Ψx-Ψk)
  set D2 := liftJ Ψk-liftJ Ψp
  have nX1 : ‖X1‖ ≤ 2*(B+1) := (liftJ_norm _).trans (by linarith)
  have nX2 : ‖X2‖ ≤ 2*B := (liftJ_norm _).trans (by linarith)
  have nD1 : ‖D1‖ ≤ 2*δ₁ := (liftJ_norm _).trans (by linarith)
  have hD : X1-X2=D1+D2 := by simp only [X1,X2,D1,D2,← liftJ_sub]; abel
  have key : X1*Y*X1ᵀ-X2*Y*X2ᵀ=(X1-X2)*Y*X1ᵀ+X2*(Y*(X1-X2)ᵀ) := by
    rw [transpose_sub]; noncomm_ring
  have hY0 := hsN_nonneg Y
  have l1 : hsN ((X1-X2)*Y) ≤ 2*δ₁*b+δ₂ := by
    rw [hD,add_mul]
    refine (hsN_add _ _).trans ?_
    have := (hsN_mul_left D1 Y).trans (mul_le_mul nD1 hY hY0 (by positivity))
    linarith
  have l2 : hsN (Y*(X1-X2)ᵀ) ≤ 2*δ₁*b+δ₂ := by
    rw [hD,transpose_add,mul_add]
    refine (hsN_add _ _).trans ?_
    have := (hsN_mul_right Y D1ᵀ).trans (mul_le_mul hY ((transpose_norm192 _).trans_le nD1) (norm_nonneg _) hb.le)
    linarith
  have T : hsN (X1*Y*X1ᵀ-X2*Y*X2ᵀ) ≤ δ := by
    rw [key]
    refine (hsN_add _ _).trans ?_
    have m1 := (hsN_mul_right ((X1-X2)*Y) X1ᵀ).trans
      (mul_le_mul l1 ((transpose_norm192 _).trans_le nX1) (norm_nonneg _) (by positivity))
    have m2 := (hsN_mul_left X2 (Y*(X1-X2)ᵀ)).trans
      (mul_le_mul nX2 l2 (hsN_nonneg _) (by positivity))
    have q : 2*δ₁*b+δ₂ ≤ δ/(4*(B+2)) := by
      have : 2*δ₁*b ≤ δ/(8*(B+2)) := by
        have h1 : 2*δ₁*b ≤ 2*(δ/(16*(B+2)*(b+1)))*(b+1) := by nlinarith
        have h2 : 2*(δ/(16*(B+2)*(b+1)))*(b+1)=δ/(8*(B+2)) := by field_simp; ring
        linarith
      have h3 : δ/(8*(B+2))+δ/(8*(B+2))=δ/(4*(B+2)) := by field_simp; ring
      simp only [δ₂]; linarith
    have q2 : δ/(4*(B+2))*(2*(B+1)+2*B) ≤ δ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [hsN_nonneg ((X1-X2)*Y),hsN_nonneg (Y*(X1-X2)ᵀ)]
  have To : hsN (X2*oppPart Y*X2ᵀ) ≤ hsN (X1*oppPart Y*X1ᵀ)+δ := by
    have := opp_le (X1*Y*X1ᵀ-X2*Y*X2ᵀ)
    rw [opp_sub',opp_conj,opp_conj] at this
    have h := hsN_sub (X1*oppPart Y*X1ᵀ) (X1*oppPart Y*X1ᵀ-X2*oppPart Y*X2ᵀ)
    rw [sub_sub_cancel] at h
    linarith
  have en : ∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
      (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*
        fib Y p k)‖^2=slabVolume n M/2*hsN (X2*oppPart Y*X2ᵀ)^2 := by
    rw [← opp_conj,← fib_energy]
    refine sum_congr rfl fun p _ => ?_
    congr 2; congr 1; funext k; exact (fib_band hν ψ Y p k).symm
  rw [en]
  have e4 : 4*(slabVolume n M)⁻¹*(slabVolume n M/2*hsN (X2*oppPart Y*X2ᵀ)^2)=
      2*hsN (X2*oppPart Y*X2ᵀ)^2 := by field_simp; ring
  rw [e4]
  have h0 := hsN_nonneg (X2*oppPart Y*X2ᵀ)
  nlinarith


/-! ### The spectral step: `ψ(H-a_⊥)` vanishes off the angle window

Paper: "By the spectral description of `H` its eigenvalues are
`a_⊥-2cosθ_j+O(ε)`, so for `θ_*` small the product of the two multipliers
acts within the range of `E` on opposite polarizations." With `ν=1` the
mode block of `a_⊥` is `modeA k=7-2Real.cos k₂-2Real.cos k₃`; on the eigenvector
`ψ_j⊗χ_k` of `H` with eigenvalue `h_k(-2cosθ_j)` the multiplier acts by
`ψ(h_k(-2cosθ_j)-modeA k)`, and this vanishes when `θ_j` lies outside
`[θ_*,π-θ_*]`. -/

section window
variable {n M : ℕ} [NeZero M]

/-- The open-slab mode vector `φ⊗χ_k`. -/
def modeVec (φ : Fin (n+1) → ℝ) (k : Face M) : Site n M → ℂ := fun s => (φ s.1:ℂ)*modeChar k s.2

theorem mode_act {A : Matrix (Site n M) (Site n M) ℝ} (hA : TranslInv A)
    (hi : ∀ i j,A (Bonded.transInv i) (Bonded.transInv j)=A i j) (φ : Fin (n+1) → ℝ) (k : Face M) :
    complexStiffness A *ᵥ modeVec φ k=modeVec (Bonded.realBlock A k *ᵥ φ) k := by
  funext s
  obtain ⟨l,x⟩ := s
  have h := block_action hA k (fun j => (φ j:ℂ)) l x
  simp only [mulVec,dotProduct,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,modeVec] at h ⊢
  rw [h]; congr 1
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simp only [Bonded.realBlock]
  rw [Bonded.modeBlock_real hi]

theorem perp_mode (φ : Fin (n+1) → ℝ) (k : Face M) :
    complexStiffness (perpOp 1 n M) *ᵥ modeVec φ k=(modeA k:ℂ) • modeVec φ k := by
  funext s
  obtain ⟨l,x⟩ := s
  rw [perp_stencil]
  have e1 := modeChar_e1 k
  have e2 := modeChar_e2 k
  simp only [cycleAction,yUnit,zUnit,modeVec,Pi.smul_apply,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    add_zero,sub_eq_add_neg,Prod.fst_neg,Prod.snd_neg,neg_zero,
    modeChar_add,modeA,transEig]
  push_cast at e1 e2 ⊢
  linear_combination (-((φ l:ℂ)*modeChar k x))*e1+(-((φ l:ℂ)*modeChar k x))*e2

theorem cfc_symm {A : Matrix (Site n M) (Site n M) ℝ} (f : ℝ → ℝ) : (cfc f A)ᵀ=cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := by cfc_tac
  simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq

/-- **The multiplier on the eigenvectors of `H`.** -/
theorem exact_mode_eigen {ε : ℝ} (he : 0 ≤ ε) (f : ℝ → ℝ) {φ : Fin (n+1) → ℝ} {k : Face M} {lam : ℝ}
    (hφ : Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ=lam • φ) :
    complexStiffness (cfc f (exactStiffness n M 1 1 ε-perpOp 1 n M)) *ᵥ modeVec φ k=
      (f (lam-modeA k):ℂ) • modeVec φ k := by
  have sa : IsSelfAdjoint (exactStiffness n M 1 1 ε-perpOp 1 n M) := by
    rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,transpose_sub,
      exact_symm,perp_symm one_pos]
  refine cfc_eigen sa f ?_
  have hA := exactStiffness_translInv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one he
  have hi := Bonded.stiffness_inv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one he
  have cs : complexStiffness (exactStiffness n M 1 1 ε-perpOp 1 n M)=
      complexStiffness (exactStiffness n M 1 1 ε)-complexStiffness (perpOp 1 n M) := by
    ext i j; simp [complexStiffness]
  rw [cs,sub_mulVec,mode_act hA hi,perp_mode,hφ]
  funext s
  simp only [modeVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  push_cast; ring

/-- **Off the window the multiplier vanishes**: for `ψ` supported in
`(-1,1)`, `cosθ_*≥3/4` and `ε` small, `ψ(h_k(-2cosθ)-modeA k)=0` when
`θ<θ_*` or `θ>π-θ_*`. -/
theorem window_zero {f : ℝ → ℝ} (hf : ∀ x,1 ≤ |x| → f x=0) {θs : ℝ} (hθπ : θs ≤ π/2)
    (hθs : 3/4 ≤ Real.cos θs) {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (hf2 : ε*Bonded.fSum ≤ 1/2)
    (k : Face M) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (hw : θ<θs ∨ π-θs<θ) :
    f (Bonded.hMode M ε k (-2*Real.cos θ)-modeA k)=0 := by
  apply hf
  rw [Bonded.hMode_cos ε k h0 hπ]
  have s := Bonded.symbol_abs_le Bonded.sK_pos (Bonded.hdecK he hsm k) θ
  have hb : |ε*symbolOf (Bonded.modeKernel M 1 1 ε k) θ| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg he]
    calc ε*|symbolOf (Bonded.modeKernel M 1 1 ε k) θ| ≤ ε*Bonded.fSum :=
          mul_le_mul_of_nonneg_left (by unfold Bonded.fSum; exact s) he
      _ ≤ 1/2 := hf2
  have pp := Real.pi_pos
  rcases hw with h | h
  · have c := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) h
    rw [le_abs]; right
    linarith [(abs_le.1 hb).1,(abs_le.1 hb).2]
  · have c := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hπ h
    rw [Real.cos_pi_sub] at c
    rw [le_abs]; left
    linarith [(abs_le.1 hb).1,(abs_le.1 hb).2]

/-- Both legs: a symmetric `C` with eigenvectors `v,w` multiplies the
coefficient of `Z` on `v⊗w` by the two eigenvalues. -/
theorem two_leg_coef (C Z : Matrix (Site n M) (Site n M) ℝ) (hC : Cᵀ=C) {v w : Site n M → ℂ} {a c : ℂ}
    (hv : complexStiffness C *ᵥ v=a • v) (hw : complexStiffness C *ᵥ w=c • w) :
    v ⬝ᵥ (complexStiffness (C*Z*Cᵀ) *ᵥ w)=a*c*(v ⬝ᵥ (complexStiffness Z *ᵥ w)) := by
  have ct : (complexStiffness C)ᵀ=complexStiffness C := by
    ext x y; simp only [transpose_apply,complexStiffness,map_apply]; rw [← transpose_apply C x y,hC]
  have lv : v ᵥ* complexStiffness C=a • v := by rw [← mulVec_transpose,ct,hv]
  rw [hC,cstiff_mul,cstiff_mul,← mulVec_mulVec,← mulVec_mulVec,hw,dotProduct_mulVec,lv,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- **Lemma le:inner-band, the spectral step.** For `ψ` supported in
`(-1,1)`, `θ_*` small and `ε` small, the two-leg multiplier `ψ(H-a_⊥)`
multiplies the coefficient of `Z` on a pair of eigenvectors of `H` by
`ψ(h_k(-2cosθ)-modeA k)ψ(h_{k'}(-2cosθ')-modeA k')`, which vanishes unless
both normal angles lie in `[θ_*,π-θ_*]`; so the result lies in the range
of `E`. -/
theorem band_window {ψ : ℝ → ℝ} (hψ : ∀ x,1 ≤ |x| → ψ x=0) {θs : ℝ} (hθπ : θs ≤ π/2)
    (hθs : 3/4 ≤ Real.cos θs) :
    ∃ e>0,∀ {ε : ℝ},0 ≤ ε → ε ≤ e → ∀ (n M : ℕ) [NeZero M] (k k' : Face M) (φ φ' : Fin (n+1) → ℝ) (θ θ' : ℝ),
      θ ∈ Icc 0 π → θ' ∈ Icc 0 π →
      Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ=Bonded.hMode M ε k (-2*Real.cos θ) • φ →
      Bonded.realBlock (exactStiffness n M 1 1 ε) k' *ᵥ φ'=Bonded.hMode M ε k' (-2*Real.cos θ') • φ' →
      ∀ Z : Matrix (Site n M) (Site n M) ℝ,
        modeVec φ k ⬝ᵥ (complexStiffness (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)*Z*
            (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))ᵀ) *ᵥ modeVec φ' k')=
          (ψ (Bonded.hMode M ε k (-2*Real.cos θ)-modeA k):ℂ)*ψ (Bonded.hMode M ε k' (-2*Real.cos θ')-modeA k')*
            (modeVec φ k ⬝ᵥ (complexStiffness Z *ᵥ modeVec φ' k')) ∧
        ((θ<θs ∨ π-θs<θ) ∨ (θ'<θs ∨ π-θs<θ') →
          modeVec φ k ⬝ᵥ (complexStiffness (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M)*Z*
            (cfc ψ (exactStiffness n M 1 1 ε-perpOp 1 n M))ᵀ) *ᵥ modeVec φ' k')=0) := by
  have w0 : 0 ≤ |n3W 1 1|+|Bonded.fSum| := by positivity
  refine ⟨1/(2*(|n3W 1 1|+|Bonded.fSum|+1)),by positivity,fun {ε} he he1 n M _ k k' φ φ' θ θ' hθ hθ' hφ hφ' Z => ?_⟩
  have q : ε*(|n3W 1 1|+|Bonded.fSum|+1) ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at he1; nlinarith
  have hsm : ε*n3W 1 1 ≤ 1/2 := by nlinarith [le_abs_self (n3W 1 1),abs_nonneg Bonded.fSum]
  have hf2 : ε*Bonded.fSum ≤ 1/2 := by nlinarith [le_abs_self Bonded.fSum,abs_nonneg (n3W 1 1)]
  have eq := two_leg_coef _ Z (cfc_symm ψ) (exact_mode_eigen he ψ hφ) (exact_mode_eigen he ψ hφ')
  refine ⟨eq,fun h => ?_⟩
  rw [eq]
  rcases h with h | h
  · rw [window_zero hψ hθπ hθs he hsm hf2 k hθ.1 hθ.2 h]; simp
  · rw [window_zero hψ hθπ hθs he hsm hf2 k' hθ'.1 hθ'.2 h]; simp

end window

end
end SlabHeat3D.EulerSum
