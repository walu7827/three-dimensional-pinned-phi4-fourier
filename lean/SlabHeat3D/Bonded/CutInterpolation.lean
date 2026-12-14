import SlabHeat3D.Bonded.StaticRankBounds
import SlabHeat3D.ClosedIntervalIntegral

/-! # M3, Lemma st-symbol: lowering the strength of a group of bonds

Paper (proof of Lemma st-symbol): "Cut the two groups of bonds just
outside the slab and lower their strength continuously from one to zero.
Each step inserts the cumulant of a local squared bond."

For a set `S` of normal bonds the strength is `t ∈ [0,1]` on `S` and one
elsewhere. The Gibbs expectation of a tempered observable is
differentiable in `t` on `[0,1]` and its derivative is minus the
covariance with the cut bond energy `(g/2)∑_{j∈S}∑_a (q_{j+1,a}-q_{j,a})^2`.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "J₀" => Set.Icc (0:ℝ) 1

def clampUnit (t : ℝ) : ℝ := max 0 (min t 1)

theorem clampUnit_nonneg (t : ℝ) : 0≤clampUnit t := le_max_left _ _
theorem clampUnit_le_one (t : ℝ) : clampUnit t≤1 := max_le zero_le_one (min_le_right _ _)
theorem clampUnit_of_mem {t : ℝ} (ht : t ∈ J₀) : clampUnit t=t := by
  unfold clampUnit; rw [min_eq_left ht.2,max_eq_right ht.1]

/-- Strength `t` (clamped to `[0,1]`) on the bonds of `S`, one elsewhere. -/
@[reducible] def cutBonds (S : Finset (Fin n)) (t : ℝ) : BondWeights n :=
  ⟨fun j => if j ∈ S then clampUnit t else 1,
   fun j => by beta_reduce; split_ifs <;> simp [clampUnit_nonneg],
   fun j => by beta_reduce; split_ifs <;> simp [clampUnit_le_one]⟩

theorem cutBonds_w (S : Finset (Fin n)) (t : ℝ) (j : Fin n) :
    @BondWeights.w n (cutBonds S t) j=if j ∈ S then clampUnit t else 1 := rfl

/-- The energy of the cut bonds at full strength. -/
def cutEnergy (S : Finset (Fin n)) (g : ℝ) (q : Field n M) : ℝ :=
  g/2*∑ j ∈ S,∑ a : Face M,(q (j.succ,a)-q (j.castSucc,a))^2

theorem cutEnergy_nonneg (S : Finset (Fin n)) {g : ℝ} (hg : 0≤g) (q : Field n M) :
    0≤cutEnergy S g q := by
  unfold cutEnergy; positivity

theorem cut_hamiltonian (S : Finset (Fin n)) (t ν g ε : ℝ) (q p : Field n M) :
    @hamiltonian n M _ (cutBonds S t) ν g ε q p=
      @hamiltonian n M _ (cutBonds S 0) ν g ε q p+clampUnit t*cutEnergy S g q := by
  unfold hamiltonian potential cutEnergy
  simp only [bondW,cutBonds_w,clampUnit_of_mem (⟨le_rfl,zero_le_one⟩ : (0:ℝ) ∈ J₀)]
  have e : ∀ X : Fin n → ℝ,(∑ j,(if j ∈ S then clampUnit t else 1)*X j)=
      (∑ j,(if j ∈ S then 0 else 1)*X j)+clampUnit t*∑ j ∈ S,X j := by
    intro X
    rw [Finset.mul_sum,← Finset.sum_filter_add_sum_filter_not univ (· ∈ S),
      ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S) (fun j => (if j ∈ S then 0 else 1)*X j)]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    have a : ∑ j ∈ S,(if j ∈ S then clampUnit t else 1)*X j=∑ j ∈ S,clampUnit t*X j :=
      Finset.sum_congr rfl fun j hj => by simp [hj]
    have b : ∑ j ∈ S,(if j ∈ S then (0:ℝ) else 1)*X j=0 :=
      Finset.sum_eq_zero fun j hj => by simp [hj]
    have c : ∑ j ∈ univ.filter (fun j => j ∉ S),(if j ∈ S then clampUnit t else 1)*X j=
        ∑ j ∈ univ.filter (fun j => j ∉ S),(if j ∈ S then (0:ℝ) else 1)*X j :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [a,b,c]; ring
  simp only [← Finset.mul_sum]
  rw [e (fun j => ∑ a : Face M,(q (j.succ,a)-q (j.castSucc,a))^2)]
  ring

/-- The Gibbs law with the bonds of `S` at strength `t`. -/
def cutLaw (S : Finset (Fin n)) (ν g ε t : ℝ) : Measure Ph :=
  @staticLaw n M _ (cutBonds S t) ν g ε 0 1

def cutWeight (S : Finset (Fin n)) (ν g ε t : ℝ) (x : Ph) : ℝ :=
  @staticWeight n M _ (cutBonds S t) ν g ε 0 1 x

theorem cut_weight (S : Finset (Fin n)) (ν g ε t : ℝ) (x : Ph) :
    cutWeight S ν g ε t x=cutWeight S ν g ε 0 x*Real.exp (-(clampUnit t*cutEnergy S g x.1)) := by
  unfold cutWeight staticWeight
  rw [cut_hamiltonian S t,← Real.exp_add]; congr 1; ring

theorem cut_energy_growth (S : Finset (Fin n)) (g : ℝ) : TG (fun x : Ph => cutEnergy S g x.1) := by
  unfold cutEnergy
  refine (Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.sum fun j _ =>
    Function.HasTemperateGrowth.sum fun a _ => (?_ : TG _).pow 2)
  exact (phase_position_temperate _).sub (phase_position_temperate _)

def cutMass (S : Finset (Fin n)) (M : ℕ) [NeZero M] (ν g ε t : ℝ) : ℝ :=
  @staticMass n M _ (cutBonds S t) ν g ε 0 1

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (S : Finset (Fin n))

include hν hg he in
theorem cut_weight_integrable (t : ℝ) {f : Ph → ℝ} (hf : TG f) :
    Integrable (fun x => cutWeight S ν g ε t x*f x) :=
  @static_weight_integrable n M _ (cutBonds S t) ν g ε hν hg he 0 (fun _ => le_rfl) 1
    ⟨zero_le_one,le_rfl⟩ f hf

include hν hg he in
theorem cut_integral_deriv {f : Ph → ℝ} (hf : TG f) {h : ℝ} (hh : h ∈ J₀) :
    HasDerivWithinAt (fun t => ∫ x,cutWeight S ν g ε t x*f x)
      (∫ x : Ph,cutWeight S ν g ε h x*(-(cutEnergy S g x.1*f x))) J₀ h := by
  let E := fun x : Ph => cutEnergy S g x.1
  have hE : TG E := cut_energy_growth S g
  refine closed_interval_integral_deriv (fun t x => cutWeight S ν g ε t x*f x)
    (fun t x => cutWeight S ν g ε t x*(-(E x*f x)))
    (fun x => cutWeight S ν g ε 0 x*|E x*f x|)
    (fun t _ => cut_weight_integrable hν hg he S t hf) ?_ ?_ ?_ hh
  · have := (cut_weight_integrable hν hg he S 0 (hE.mul hf)).norm
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0≤cutWeight S ν g ε 0 x from (Real.exp_pos _).le)]
  · intro x t ht
    have d : HasDerivAt (fun r => cutWeight S ν g ε 0 x*Real.exp (-(r*E x))*f x)
        (cutWeight S ν g ε 0 x*Real.exp (-(t*E x))*(-(E x*f x))) t := by
      have := (((hasDerivAt_id' t).mul_const (E x)).neg.exp.const_mul
        (cutWeight S ν g ε 0 x)).mul_const (f x)
      convert this using 1
      simp only [Pi.neg_apply]; ring
    refine (d.hasDerivWithinAt.congr (fun r hr => ?_) ?_).congr_deriv ?_
    · simp only [cut_weight S ν g ε r x,clampUnit_of_mem hr,E]
    · simp only [cut_weight S ν g ε t x,clampUnit_of_mem ht,E]
    · simp only [cut_weight S ν g ε t x,clampUnit_of_mem ht,E]
  · intro x t _
    dsimp only
    rw [cut_weight S ν g ε t x,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0≤cutWeight S ν g ε 0 x from (Real.exp_pos _).le),
      abs_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (-(clampUnit t*E x))≤1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (clampUnit_nonneg t) (cutEnergy_nonneg S hg x.1)))
    have w0 : 0≤cutWeight S ν g ε 0 x := (Real.exp_pos _).le
    calc cutWeight S ν g ε 0 x*Real.exp (-(clampUnit t*E x))*|E x*f x|
        ≤ cutWeight S ν g ε 0 x*1*|E x*f x| := by gcongr
      _ = _ := by ring


include hν hg he in
theorem cut_mass_pos (t : ℝ) : 0<cutMass S M ν g ε t :=
  @static_mass_pos n M _ (cutBonds S t) ν g ε hν hg he 0 (fun _ => le_rfl) 1 ⟨zero_le_one,le_rfl⟩

include hν hg he in
theorem cut_expectation (t : ℝ) (f : Ph → ℝ) :
    (∫ x,f x ∂cutLaw S ν g ε t)=(∫ x,cutWeight S ν g ε t x*f x)/cutMass S M ν g ε t :=
  @static_expectation n M _ (cutBonds S t) ν g ε hν hg he 0 (fun _ => le_rfl) 1
    ⟨zero_le_one,le_rfl⟩ f

include hν hg he in
/-- **Lowering the cut bonds: `∂_t μ_t(f) = -Cov_t(f, E_S)`.** -/
theorem cut_observable_deriv {f : Ph → ℝ} (hf : TG f) {h : ℝ} (hh : h ∈ J₀) :
    HasDerivWithinAt (fun t => ∫ x,f x ∂cutLaw S ν g ε t)
      (-((∫ x,cutEnergy S g x.1*f x ∂cutLaw S ν g ε h)-
        (∫ x : Ph,cutEnergy S g x.1 ∂cutLaw S ν g ε h)*(∫ x,f x ∂cutLaw S ν g ε h))) J₀ h := by
  have hp := cut_mass_pos (M:=M) hν hg he S h
  have dz : HasDerivWithinAt (fun t => cutMass S M ν g ε t)
      (∫ x : Ph,cutWeight S ν g ε h x*(-(cutEnergy S g x.1*1))) J₀ h := by
    have := cut_integral_deriv (M:=M) hν hg he S (Function.HasTemperateGrowth.const (1:ℝ)) hh
    simp only [mul_one] at this ⊢
    exact this
  have b := (cut_integral_deriv hν hg he S hf hh).div dz hp.ne'
  have ex (t : ℝ) := cut_expectation hν hg he S t f
  refine (b.congr (fun t _ => ex t) (ex h)).congr_deriv ?_
  rw [cut_expectation hν hg he S h,cut_expectation hν hg he S h,cut_expectation hν hg he S h]
  have i1 : (∫ x : Ph,cutWeight S ν g ε h x*(-(cutEnergy S g x.1*f x)))=
      -∫ x : Ph,cutWeight S ν g ε h x*(cutEnergy S g x.1*f x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  have i2 : (∫ x : Ph,cutWeight S ν g ε h x*(-(cutEnergy S g x.1*1)))=
      -∫ x : Ph,cutWeight S ν g ε h x*cutEnergy S g x.1 := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [i1,i2]
  unfold cutMass at hp ⊢
  field_simp
  ring

end
end SlabHeat3D.Bonded
