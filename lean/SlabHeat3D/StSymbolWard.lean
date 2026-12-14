import SlabHeat3D.PositionWard

/-! # M3, Lemma st-symbol: the Ward identity for the exact stiffness

Paper (proof of Lemma st-symbol): "Let `Σ=μ[qq^T]` and `N_3=μ[q^{∘3}q^T]`.
Since `μ[(Kq+εq^{∘3})q^T]=I`, `H=K+εN_3H`."

Here `μ` is the Gibbs measure of the slab, `K` the harmonic stiffness,
`H=Σ^{-1}` the exact stiffness. The identity `KΣ+εN_3=I` is the position
integration by parts `position_power_ward` with `m=1`; `Σ` is positive
definite because the Gibbs density is positive.
-/

namespace SlabHeat3D
open Finset Matrix MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

/-- `Σ=μ[qq^T]`. -/
def gibbsCov (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  fun i j => positionMoment ν g ε i j 1 1
/-- `N_3=μ[q^{∘3}q^T]`, `(N_3)_{ji}=μ[q_j^3q_i]`. -/
def gibbsN3 (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  fun j i => positionMoment ν g ε i j 1 3

include hν hg he in
/-- **`KΣ+εN_3=I`.** -/
theorem gibbs_ward_matrix : K*gibbsCov n M ν g ε+ε • gibbsN3 n M ν g ε=1 := by
  haveI := gibbs_probability (n:=n) (M:=M) hν hg he
  ext j i
  have h := position_power_ward hν hg he i j 1
  simp only [Nat.cast_one,one_mul,Nat.sub_self,pow_zero,integral_const,smul_eq_mul,mul_one,
    probReal_univ] at h
  have sym (a : I) : positionMoment ν g ε i a 1 1=gibbsCov n M ν g ε a i := by
    simp only [gibbsCov,positionMoment]; congr 1; funext x; ring
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [mulVec,dotProduct,sym] at h
  rw [show gibbsN3 n M ν g ε j i=positionMoment ν g ε i j 1 3 from rfl,h]
  simp [Pi.single_apply,Matrix.one_apply]

include hν hg he in
theorem gibbs_open_pos : Measure.IsOpenPosMeasure G := by
  constructor
  intro U hU hne h0
  set Z := partition n M ν g ε
  have hz : 0<Z := partition_pos hν hg he
  rw [gibbs,withDensity_apply _ hU.measurableSet] at h0
  have hm : Measurable (fun x : Ph => ENNReal.ofReal (weight ν g ε x.1 x.2/Z)) :=
    ((weight_continuous (n:=n) (M:=M) ν g ε).div_const Z).measurable.ennreal_ofReal
  rw [lintegral_eq_zero_iff hm] at h0
  have : volume U=0 := by
    have h1 : ∀ᵐ x ∂(volume.restrict U),False := by
      filter_upwards [h0] with x hx
      have : 0<weight ν g ε x.1 x.2/Z := div_pos (Real.exp_pos _) hz
      simp only [Pi.zero_apply,ENNReal.ofReal_eq_zero] at hx; linarith
    rw [ae_iff] at h1; simpa using h1
  exact hU.measure_ne_zero volume hne this

include hν hg he in
/-- **`Σ` is positive definite.** -/
theorem gibbs_cov_pos (v : Conf) (hv : v ≠ 0) : 0<v ⬝ᵥ (gibbsCov n M ν g ε *ᵥ v) := by
  haveI := gibbs_open_pos (n:=n) (M:=M) hν hg he
  let f : Ph → ℝ := fun x => (∑ i,v i*x.1 i)^2
  have fc : Continuous f := by fun_prop
  have fi : Integrable f G := by
    have : Function.HasTemperateGrowth f := by
      refine (Function.HasTemperateGrowth.sum fun i _ => ?_).pow 2
      exact (Function.HasTemperateGrowth.const (v i)).mul (phase_position_temperate i)
    exact position_test_integrable hν hg he this
  have e : v ⬝ᵥ (gibbsCov n M ν g ε *ᵥ v)=∫ x,f x ∂G := by
    have hint (i j : I) := (position_monomial_integrable hν hg he i j 1 1).const_mul (v i*v j)
    simp only [dotProduct,mulVec,gibbsCov,positionMoment,mul_sum,f,sq,sum_mul]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => by
      simpa [mul_comm,mul_left_comm,mul_assoc] using hint i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => by simpa [mul_comm,mul_left_comm,mul_assoc] using hint i j)]
    refine sum_congr rfl fun j _ => ?_
    rw [← integral_mul_const,← integral_const_mul]; congr 1; funext x; ring
  rw [e,integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) fi]
  have op : IsOpen (Function.support f) := fc.isOpen_support
  obtain ⟨i,hi⟩ : ∃ i,v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
  have ne : (Function.support f).Nonempty := by
    refine ⟨(v,0),?_⟩
    simp only [Function.mem_support,f,ne_eq,pow_eq_zero_iff two_ne_zero]
    have : 0<∑ j,v j*v j := by
      have := sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
      exact this
    exact this.ne'
  exact op.measure_pos G ne

include hν hg he in
theorem gibbs_cov_unit : IsUnit (gibbsCov n M ν g ε) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  by_contra ne
  have := gibbs_cov_pos (n:=n) (M:=M) hν hg he (a-b) (sub_ne_zero.mpr ne)
  rw [Matrix.mulVec_sub,hab,sub_self,dotProduct_zero] at this
  exact lt_irrefl 0 this

/-- The exact stiffness `H=Σ^{-1}`. -/
def exactStiffness (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  (gibbsCov n M ν g ε)⁻¹

include hν hg he in
/-- **`H=K+εN_3H`.** -/
theorem exact_stiffness_ward :
    exactStiffness n M ν g ε=K+ε • (gibbsN3 n M ν g ε*exactStiffness n M ν g ε) := by
  have w := gibbs_ward_matrix (n:=n) (M:=M) hν hg he
  have u := gibbs_cov_unit (n:=n) (M:=M) hν hg he
  have hH : gibbsCov n M ν g ε*exactStiffness n M ν g ε=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have := congrArg (· * exactStiffness n M ν g ε) w
  simp only [add_mul,Matrix.mul_assoc,hH,Matrix.mul_one,one_mul,Matrix.smul_mul] at this
  exact this.symm

end
end SlabHeat3D
