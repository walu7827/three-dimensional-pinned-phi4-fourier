import SlabHeat3D.Local215Roots
import SlabHeat3D.BarePeriodicRoot

/-!
# M4: exponential locality of the bare periodic square root (input of le:gr-cost)

growing.tex, le:gr-cost: "the same holds for bare periodic propagation in both
time directions", by "the exponential locality of the one-leg propagation".
For the open slab this came from `roots_decay215` (polynomial approximation of
`x^{±1/2}` on the spectral interval, entries of `K^d` vanishing beyond `d`
steps). Here the same argument is run once abstractly (`local_cfc_decay`: a
symmetric matrix supported within one step of a metric, with spectrum in
`[u,v]`, `0<u`, has `|f(A)_{ij}|≤Lq^{d(i,j)}` for `f=x^b`, with `L,q` depending
only on `u,v,b`) and applied to the bare periodic stiffness with the torus
metric: it is supported within one torus step (`bare_periodic_support`) and
`ν²≤K≤ν²+12` (`bare_periodic_upper`).
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {X : Type} [Fintype X] [DecidableEq X] (d : X → X → ℕ)

/-- Support within `r` steps. -/
def stepRange (r : ℕ) (A : Matrix X X ℝ) : Prop := ∀ i j,r<d i j → A i j=0

variable {d}

theorem stepRange_mul (htri : ∀ i j k,d i k ≤ d i j+d j k) {r s : ℕ} {A B : Matrix X X ℝ}
    (h : stepRange d r A) (b : stepRange d s B) : stepRange d (r+s) (A*B) := by
  intro i j far
  rw [mul_apply]
  refine sum_eq_zero fun k _ => ?_
  have t := htri i k j
  by_cases e : r<d i k
  · rw [h i k e,zero_mul]
  · rw [b k j (by omega),mul_zero]

theorem stepRange_aeval (h0 : ∀ i,d i i=0) (htri : ∀ i j k,d i k ≤ d i j+d j k) {A : Matrix X X ℝ}
    (hA : stepRange d 1 A) (P : Polynomial ℝ) : stepRange d P.natDegree (Polynomial.aeval A P) := by
  have pow (k : ℕ) : stepRange d k (A^k) := by
    induction k with
    | zero =>
      intro i j far
      have ne : i≠j := by rintro rfl; simp [h0] at far
      rw [pow_zero,one_apply_ne ne]
    | succ k ih =>
      rw [pow_succ]
      exact stepRange_mul htri ih hA
  intro i j far
  rw [Polynomial.aeval_eq_sum_range,Matrix.sum_apply]
  refine sum_eq_zero fun k hk => ?_
  have lt := mem_range.mp hk
  rw [Matrix.smul_apply,pow k i j (by omega),smul_zero]

/-- The operator norm of `f(A)` is at most the supremum of `|f|` on the spectrum. -/
theorem cfc_norm_le {A : Matrix X X ℝ} (H : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ A))
    {δ : ℝ} (hd : 0<δ) (b : ∀ x ∈ spectrum ℝ A,|f x|≤δ) : ‖cfc f A‖≤δ := by
  let B := cfc f A
  have ht : Bᵀ=B := by
    have h : IsSelfAdjoint B := by unfold B; cfc_tac
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq
  have h : B*B≤algebraMap ℝ (Matrix X X ℝ) (δ^2) := by
    unfold B
    rw [←cfc_mul f f A hf hf]
    apply (cfc_le_algebraMap_iff _ _ A (hf.mul hf) H).mpr
    intro x hx
    rw [←sq]
    exact sq_le_sq.mpr ((b x hx).trans (le_abs_self _))
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro y
  have q := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y.ofLp
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Algebra.algebraMap_eq_smul_one,
    smul_mulVec,one_mulVec,dotProduct_smul,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,ht] at q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ofLp_toEuclideanCLM]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [sq,dotProduct] at q ⊢
  exact q

/-- **Exponential locality of spectral powers**, uniform in the matrix. -/
theorem local_cfc_decay {u v : ℝ} (hu : 0<u) (hv : 0 ≤ v) (b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc u v)) (e : ∀ x : ℝ,0<x → f x=x^b) :
    ∃ q ∈ Ioo (0:ℝ) 1,∃ L>0,∀ (X : Type) [Fintype X] [DecidableEq X] (d : X → X → ℕ),
      (∀ i,d i i=0) → (∀ i j k,d i k ≤ d i j+d j k) → ∀ A : Matrix X X ℝ,IsSelfAdjoint A →
      stepRange d 1 A → spectrum ℝ A ⊆ Icc u v → ∀ i j,|(cfc f A) i j| ≤ L*q^(d i j) := by
  obtain ⟨q,hq,L,lp,approx⟩ := series215 hu hv b
  refine ⟨q,hq,L,lp,?_⟩
  intro X _ _ d h0 htri A H hA sub i j
  obtain ⟨P,deg,err⟩ := approx (d i j)
  have z : (Polynomial.aeval A P) i j=0 := by
    rcases deg with rfl|dg
    · simp
    · exact stepRange_aeval h0 htri hA P i j dg
  have dp := mul_pos lp (pow_pos hq.1 (d i j))
  have w : ‖cfc f A-Polynomial.aeval A P‖≤L*q^(d i j) := by
    rw [←cfc_polynomial P _ H,←cfc_sub _ _ _ (hf.mono sub) P.continuous.continuousOn]
    refine cfc_norm_le H _ ((hf.mono sub).sub P.continuous.continuousOn) dp fun x hx => ?_
    rw [e x (hu.trans_le (sub hx).1)]
    exact err x (sub hx)
  have r := entry192 dp.le (array192 w) i j
  rw [Matrix.sub_apply,z,sub_zero] at r
  exact r

end generic

section torus
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- A normal index read in `ZMod (n+1)`. -/
def zN (x : Fin (n+1)) : ZMod (n+1) := x

theorem zN_add (a b : Fin (n+1)) : zN (a+b)=zN a+zN b := rfl
theorem zN_neg (a : Fin (n+1)) : zN (-a)=-zN a := rfl
theorem zN_zero : zN (0 : Fin (n+1))=0 := rfl
theorem zN_one : zN (1 : Fin (n+1))=1 := rfl

/-- The torus length of a site displacement. -/
def tnorm (x : Site n M) : ℕ :=
  (zN x.1).valMinAbs.natAbs+x.2.1.valMinAbs.natAbs+x.2.2.valMinAbs.natAbs

/-- **The torus metric**: the slab steps with the normal direction closed. -/
def torusSteps (i j : I) : ℕ := tnorm (j-i)

theorem vm_add_le {m : ℕ} (a b : ZMod m) : (a+b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs+b.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem vm_le_val {m : ℕ} [NeZero m] (a : ZMod m) : a.valMinAbs.natAbs ≤ a.val := by
  rw [ZMod.valMinAbs_natAbs_eq_min]; exact min_le_left _ _

theorem vm_one {m : ℕ} [NeZero m] : (1 : ZMod m).valMinAbs.natAbs ≤ 1 := by
  refine (vm_le_val _).trans ?_
  rcases Nat.lt_or_ge m 2 with h|h
  · interval_cases m
    · exact absurd rfl (NeZero.ne 0)
    · simp [ZMod.val]
  · haveI : Fact (1<m) := ⟨by omega⟩
    rw [ZMod.val_one]

theorem tnorm_add (a b : I) : tnorm (a+b) ≤ tnorm a+tnorm b := by
  unfold tnorm
  have h1 := vm_add_le (zN a.1) (zN b.1)
  have h2 := vm_add_le a.2.1 b.2.1
  have h3 := vm_add_le a.2.2 b.2.2
  simp only [Prod.fst_add,Prod.snd_add,zN_add]
  omega

theorem tnorm_neg (a : I) : tnorm (-a)=tnorm a := by
  unfold tnorm
  simp only [Prod.fst_neg,Prod.snd_neg,zN_neg,ZMod.natAbs_valMinAbs_neg]

theorem tnorm_zero : tnorm (0 : I)=0 := by
  unfold tnorm; simp [zN_zero]

theorem torusSteps_self (i : I) : torusSteps i i=0 := by simp [torusSteps,tnorm_zero]

theorem torusSteps_tri (i j k : I) : torusSteps i k ≤ torusSteps i j+torusSteps j k := by
  unfold torusSteps
  rw [show k-i=(j-i)+(k-j) by abel]
  exact tnorm_add _ _

theorem torusSteps_symm (i j : I) : torusSteps i j=torusSteps j i := by
  unfold torusSteps; rw [← tnorm_neg,neg_sub]

theorem tnorm_units : tnorm (normalUnit n M) ≤ 1 ∧ tnorm (yUnit n M) ≤ 1 ∧ tnorm (zUnit n M) ≤ 1 := by
  have a := vm_one (m:=n+1)
  have b := vm_one (m:=M)
  refine ⟨?_,?_,?_⟩ <;> simp only [tnorm,normalUnit,yUnit,zUnit,zN_one,zN_zero] <;> simp <;> omega

theorem bare_per_stencil (ν : ℝ) (q : Field n M) (i : I) :
    (barePeriodic ν n M *ᵥ q) i=ν^2*q i+(cycleDifference (normalUnit n M) q i+
      cycleDifference (yUnit n M) q i+cycleDifference (zUnit n M) q i) := by
  have h := torus_hartree_stencil (n:=n) (M:=M) ν 1 0 0 q i
  unfold barePeriodic; rw [h]; simp

/-- **The bare periodic stiffness reaches one torus step.** -/
theorem bare_periodic_support (ν : ℝ) : stepRange torusSteps 1 (barePeriodic ν n M) := by
  intro i j far
  have hu := tnorm_units (n:=n) (M:=M)
  have ne : ∀ u : I,tnorm u ≤ 1 → i+u ≠ j ∧ i-u ≠ j := by
    intro u hu1
    constructor
    · intro e; have : j-i=u := by rw [← e]; abel
      unfold torusSteps at far; rw [this] at far; omega
    · intro e; have : j-i=-u := by rw [← e]; abel
      unfold torusSteps at far; rw [this,tnorm_neg] at far; omega
  have hij : i ≠ j := by rintro rfl; simp [torusSteps_self] at far
  have e := bare_per_stencil (n:=n) (M:=M) ν (Pi.single j 1) i
  rw [mulVec_single_one] at e
  change barePeriodic ν n M i j=_ at e
  rw [e]
  obtain ⟨a1,a2⟩ := ne _ hu.1
  obtain ⟨b1,b2⟩ := ne _ hu.2.1
  obtain ⟨c1,c2⟩ := ne _ hu.2.2
  simp [cycleDifference,Pi.single_apply,hij,a1,a2,b1,b2,c1,c2]

theorem shift_sq_sum (u : I) (x : I → ℝ) : ∑ i,x (i+u)^2=∑ i,x i^2 :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

theorem cycle_form_bounds (u : I) (x : I → ℝ) :
    0 ≤ ∑ i,x i*cycleDifference u x i ∧ ∑ i,x i*cycleDifference u x i ≤ 4*∑ i,x i^2 := by
  have e1 : ∑ i,x i*x (i-u)=∑ i,x (i+u)*x i := by
    exact Fintype.sum_equiv (Equiv.subRight u) _ _ (fun i => by simp [mul_comm])
  have e : ∑ i,x i*cycleDifference u x i=2*∑ i,x i^2-2*∑ i,x i*x (i+u) := by
    simp only [cycleDifference]
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    have : ∑ i,x i*((x i-x (i+u))+(x i-x (i-u)))=∑ i,(2*x i^2-x i*x (i+u))-∑ i,x i*x (i-u) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this,e1,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hs := shift_sq_sum u x
  have up : ∑ i,x i*x (i+u) ≤ ∑ i,x i^2 := by
    have : ∑ i,x i*x (i+u) ≤ ∑ i,(x i^2+x (i+u)^2)/2 :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-x (i+u))]
    rw [← sum_div,sum_add_distrib,hs] at this; linarith
  have lo : -∑ i,x i^2 ≤ ∑ i,x i*x (i+u) := by
    have : ∑ i,-((x i^2+x (i+u)^2)/2) ≤ ∑ i,x i*x (i+u) :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i+x (i+u))]
    rw [sum_neg_distrib,← sum_div,sum_add_distrib,hs] at this; linarith
  rw [e]; constructor <;> linarith

/-- **`ν²≤K≤ν²+12`** for the bare periodic stiffness. -/
theorem bare_periodic_form (ν : ℝ) (x : I → ℝ) :
    ν^2*∑ i,x i^2 ≤ x ⬝ᵥ (barePeriodic ν n M *ᵥ x) ∧
      x ⬝ᵥ (barePeriodic ν n M *ᵥ x) ≤ (ν^2+12)*∑ i,x i^2 := by
  have e : x ⬝ᵥ (barePeriodic ν n M *ᵥ x)=ν^2*∑ i,x i^2+(∑ i,x i*cycleDifference (normalUnit n M) x i+
      ∑ i,x i*cycleDifference (yUnit n M) x i+∑ i,x i*cycleDifference (zUnit n M) x i) := by
    simp only [dotProduct,bare_per_stencil,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have a := cycle_form_bounds (normalUnit n M) x
  have b := cycle_form_bounds (yUnit n M) x
  have c := cycle_form_bounds (zUnit n M) x
  rw [e]; constructor <;> nlinarith

theorem bare_periodic_spectrum (hν : 0<ν) : spectrum ℝ (barePeriodic ν n M) ⊆ Icc (ν^2) (ν^2+12) := by
  have h := (bare_periodic_positive (n:=n) (M:=M) hν).isHermitian
  have herm (r : ℝ) : IsHermitian (algebraMap ℝ (Matrix I I ℝ) r) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [IsHermitian]
  have diag (x : I → ℝ) (r : ℝ) :
      x ⬝ᵥ ((algebraMap ℝ (Matrix I I ℝ) r) *ᵥ x)=r*∑ i,x i^2 := by
    rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,dotProduct_smul]
    simp [dotProduct,sq]
  have lo : algebraMap ℝ (Matrix I I ℝ) (ν^2) ≤ barePeriodic ν n M := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg (h.sub (herm _)) ?_)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,diag,sub_nonneg]
    exact (bare_periodic_form ν x).1
  have hi : barePeriodic ν n M ≤ algebraMap ℝ (Matrix I I ℝ) (ν^2+12) := by
    refine Matrix.le_iff.mpr (.of_dotProduct_mulVec_nonneg ((herm _).sub h) ?_)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,diag,sub_nonneg]
    exact (bare_periodic_form ν x).2
  exact fun x hx => ⟨(algebraMap_le_iff_le_spectrum h.isSelfAdjoint).mp lo x hx,
    (le_algebraMap_iff_spectrum_le h.isSelfAdjoint).mp hi x hx⟩

/-- **Exponential locality of the bare periodic root**, uniformly in `n,M`. -/
theorem bare_root_decay (hν : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] (i j : Site n M),
      |bareRoot ν n M i j| ≤ L*Real.exp (-t*torusSteps i j) := by
  obtain ⟨q,hq,L,lp,h⟩ := local_cfc_decay (sq_pos_of_pos hν) (by positivity : (0:ℝ) ≤ ν^2+12) (1/2)
    Real.sqrt Real.continuous_sqrt.continuousOn (fun x _ => Real.sqrt_eq_rpow x)
  refine ⟨-Real.log q,neg_pos.mpr (Real.log_neg hq.1 hq.2),L,lp,?_⟩
  intro n M _ i j
  have hK := bare_periodic_positive (n:=n) (M:=M) hν
  have r := h (Site n M) torusSteps torusSteps_self torusSteps_tri (barePeriodic ν n M)
    hK.isHermitian.isSelfAdjoint (bare_periodic_support ν) (bare_periodic_spectrum hν) i j
  have e : bareRoot ν n M=cfc Real.sqrt (barePeriodic ν n M) := by
    unfold bareRoot; rw [CFC.sqrt_eq_real_sqrt _ hK.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  rw [e,neg_neg,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq.1]
  exact r

end torus

end

end SlabHeat3D.EulerSum
