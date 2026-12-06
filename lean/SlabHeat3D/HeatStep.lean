import SlabHeat3D.BathIncrements

/-! One predictable step of signed stochastic heat: exact conditional mean and
conditional second moment on the original two-face preparation space. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def weightedBathStep (s h : ℝ≥0) (A : BathPort M → PreparedSample n M → ℝ) :
    PreparedSample n M → ℝ := ∑ i, A i * bathIncrement i s h

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "ℱ" => bathFiltration n M

theorem bathIncrement_L2 (s h : ℝ≥0) (i : BathPort M) :
    MemLp (bathIncrement i s h) 2 P := (bathIncrement_law hν hg hε i s h).hasGaussianLaw.memLp_two

theorem weightedBathStep_L2 (s h : ℝ≥0) {A : BathPort M → PreparedSample n M → ℝ}
    (hm : ∀ i, Measurable[ℱ s] (A i)) (hL : ∀ i, MemLp (A i) 2 P) :
    MemLp (weightedBathStep s h A) 2 P := by
  apply memLp_finset_sum'
  intro i _
  have hi := bathIncrement_L2 (n:=n) hν hg hε s h i
  apply (memLp_two_iff_integrable_sq ((hL i).1.mul hi.1)).mpr
  have ev : Measurable (fun x : BathSample M => x i h ^ 2) :=
    ((measurable_pi_apply h).comp (measurable_pi_apply i)).pow_const 2
  have hind := future_indep_past hν hg hε s ev ((hm i).pow_const 2)
  have hx := hind.integrable_mul (hL i).integrable_sq hi.integrable_sq
  simpa only [Pi.mul_apply,mul_pow] using hx

theorem weightedBathStep_condMean (s h : ℝ≥0) {A : BathPort M → PreparedSample n M → ℝ}
    (hm : ∀ i, Measurable[ℱ s] (A i)) (hL : ∀ i, MemLp (A i) 2 P) :
    P[weightedBathStep s h A | ℱ s] =ᵐ[P] (0 : PreparedSample n M → ℝ) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let I := fun (i : BathPort M) => bathIncrement (n:=n) i s h
  have hi (i : BathPort M) := bathIncrement_L2 (n:=n) hν hg hε s h i
  have ht (i : BathPort M) : Integrable (A i * I i) P := (hL i).integrable_mul (hi i)
  have hp (i : BathPort M) : P[A i * I i | ℱ s] =ᵐ[P] 0 := by
    apply (condExp_mul_of_stronglyMeasurable_left (hm i).stronglyMeasurable (ht i)
      ((hi i).integrable (by norm_num))).trans
    filter_upwards [condExp_bathIncrement (n:=n) hν hg hε s h i] with z hz
    change A i z * P[bathIncrement i s h | ℱ s] z = 0
    rw [hz,mul_zero]
  exact (condExp_finset_sum (fun i _ => ht i) (ℱ s)).trans
    ((eventuallyEq_sum (fun i _ => hp i)).trans (by simp))

theorem weightedBathStep_condSquare (s h : ℝ≥0) {A : BathPort M → PreparedSample n M → ℝ}
    (hm : ∀ i, Measurable[ℱ s] (A i)) (hL : ∀ i, MemLp (A i) 2 P) :
    P[(weightedBathStep s h A)^2 | ℱ s] =ᵐ[P] fun z => (h:ℝ) * ∑ i, (A i z)^2 := by
  classical
  let I := fun (i : BathPort M) => bathIncrement (n:=n) i s h
  let B := fun (k : BathPort M × BathPort M) => A k.1 * A k.2
  let J := fun (k : BathPort M × BathPort M) => I k.1 * I k.2
  let K := fun (k : BathPort M × BathPort M) => if k.1 = k.2 then (h:ℝ) else 0
  have hb (k) : Measurable[ℱ s] (B k) := (hm k.1).mul (hm k.2)
  have hj (k) : Integrable (J k) P := (bathIncrement_L2 hν hg hε s h k.1).integrable_mul
    (bathIncrement_L2 hν hg hε s h k.2)
  have hi (k) : IndepFun (B k) (J k) P := by
    have ev (a : BathPort M) : Measurable (fun x : BathSample M => x a h) :=
      (measurable_pi_apply h).comp (measurable_pi_apply a)
    exact future_indep_past hν hg hε s ((ev k.1).mul (ev k.2)) (hb k)
  have ht (k) : Integrable (B k * J k) P :=
    (hi k).integrable_mul ((hL k.1).integrable_mul (hL k.2)) (hj k)
  have hp (k) : P[B k * J k | ℱ s] =ᵐ[P] fun z => B k z * K k := by
    apply (condExp_mul_of_stronglyMeasurable_left (hb k).stronglyMeasurable (ht k) (hj k)).trans
    filter_upwards [condExp_bathIncrement_cross (n:=n) hν hg hε s h k.1 k.2] with z hz
    exact congrArg (fun x => B k z * x) hz
  have he : (weightedBathStep s h A)^2 = ∑ k, B k * J k := by
    ext z
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [weightedBathStep, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, sq,
      Finset.sum_mul, Finset.mul_sum, B, J, I]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [he]
  apply (condExp_finset_sum (fun k _ => ht k) (ℱ s)).trans
  apply (eventuallyEq_sum (fun k _ => hp k)).trans
  filter_upwards with z
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp [B, K, mul_ite, Finset.mul_sum, sq, mul_comm]

/-- The two faces are separate ports even if a one-layer slab shares a momentum. -/
def heatSite (i : BathPort M) : Site n M := if i.1 then right i.2 else left i.2

def signedHeatFactor (d : ℝ) (i : BathPort M) : ℝ :=
  if i.1 then -Real.sqrt (2*(1-d/2))/2 else Real.sqrt (2*(1+d/2))/2

def faceMomentum (ν g ε d : ℝ) (s : ℝ≥0) (i : BathPort M) (z : PreparedSample n M) : ℝ :=
  (preparedState ν g ε d s z).2 (heatSite i)

def heatWeight (ν g ε d : ℝ) (s : ℝ≥0) (i : BathPort M) (z : PreparedSample n M) : ℝ :=
  signedHeatFactor d i * faceMomentum ν g ε d s i z

def boundedHeatWeight (R : ℝ≥0) (ν g ε d : ℝ) (s : ℝ≥0) (i : BathPort M) (z : PreparedSample n M) : ℝ :=
  signedHeatFactor d i * max (-(R:ℝ)) (min (R:ℝ) (faceMomentum ν g ε d s i z))

theorem boundedHeatWeight_measurable (R : ℝ≥0) (d : ℝ) (s : ℝ≥0) (i : BathPort M) :
    Measurable[ℱ s] (boundedHeatWeight (n:=n) R ν g ε d s i) := by
  have hm : Measurable[ℱ s] (faceMomentum ν g ε d s i) := (measurable_pi_apply (heatSite i)).comp
    (measurable_snd.comp ((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted s))
  exact measurable_const.mul (measurable_const.max (measurable_const.min hm))

theorem boundedHeatWeight_L2 (R : ℝ≥0) (d : ℝ) (s : ℝ≥0) (i : BathPort M) :
    MemLp (boundedHeatWeight R ν g ε d s i) 2 P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hm := (boundedHeatWeight_measurable (n:=n) hν hg hε R d s i).mono
    ((bathFiltration n M).le s) le_rfl
  apply MemLp.of_bound hm.aestronglyMeasurable (|signedHeatFactor d i| *(R:ℝ))
  filter_upwards with z
  rw [Real.norm_eq_abs,boundedHeatWeight,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith [R.coe_nonneg]) (min_le_left ..)⟩

theorem boundedHeatStep_condMean (R : ℝ≥0) (d : ℝ) (s h : ℝ≥0) :
    P[weightedBathStep s h (boundedHeatWeight R ν g ε d s) | ℱ s] =ᵐ[P] 0 :=
  weightedBathStep_condMean hν hg hε s h (boundedHeatWeight_measurable hν hg hε R d s)
    (boundedHeatWeight_L2 hν hg hε R d s)

theorem boundedHeatStep_condSquare (R : ℝ≥0) (d : ℝ) (s h : ℝ≥0) :
    P[(weightedBathStep s h (boundedHeatWeight R ν g ε d s))^2 | ℱ s] =ᵐ[P]
      fun z => (h:ℝ) * ∑ i, (boundedHeatWeight R ν g ε d s i z)^2 :=
  weightedBathStep_condSquare hν hg hε s h (boundedHeatWeight_measurable hν hg hε R d s)
    (boundedHeatWeight_L2 hν hg hε R d s)

/-- The localization leaves every original path unchanged on a fixed compact
time interval once the radius is sufficiently large for that sample. -/
theorem boundedHeatWeight_on_record (d : ℝ) (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ s ≤ T, ∀ i,
      boundedHeatWeight R ν g ε d s i z = heatWeight ν g ε d s i z := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).exists_bound_of_continuousOn
    (preparedState_continuous hν hg hε d z).continuousOn
  refine ⟨b.toNNReal,?_⟩
  intro R hR s hs i
  have h₀ := hb s ⟨zero_le _,hs⟩
  have h₁ : |faceMomentum ν g ε d s i z| ≤ (R:ℝ) := by
    rw [← Real.norm_eq_abs]
    let x := preparedState ν g ε d s z
    exact (norm_le_pi_norm x.2 (heatSite i)).trans ((le_max_right ‖x.1‖ ‖x.2‖).trans
      (h₀.trans ((Real.le_coe_toNNReal _).trans hR)))
  rw [boundedHeatWeight,heatWeight,min_eq_right (abs_le.mp h₁).2,max_eq_right (abs_le.mp h₁).1]

end
end SlabHeat3D
