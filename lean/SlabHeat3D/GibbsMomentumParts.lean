import SlabHeat3D.MomentumRead
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

theorem momentum_product (b : I) {f k : Phase n M → ℝ}
    (a : ContDiff ℝ ∞ f) (c : ContDiff ℝ ∞ k) (x : Phase n M) :
    momentumD b (fun y => f y*k y) x=f x*momentumD b k x+k x*momentumD b f x := by
  unfold momentumD
  rw [fderiv_fun_mul (a.differentiable (by simp) x) (c.differentiable (by simp) x)]
  rfl

theorem momentum_times (b : I) {f : Phase n M → ℝ}
    (a : ContDiff ℝ ∞ f) (x : Phase n M) :
    momentumD b (fun y => y.2 b*f y) x=x.2 b*momentumD b f x+f x := by
  have c : ContDiff ℝ ∞ (fun y : Phase n M => y.2 b) := by fun_prop
  have e : momentumD b (fun y => y.2 b) x=1 := by
    have k := deriv_momentum_slice c x.1 x.2 b (x.2 b)
    simpa using k.symm
  rw [momentum_product b c a,e,mul_one]

theorem weight_momentum (ν g ε : ℝ) (b : I) (x : Phase n M) :
    momentumD b (fun y => weight ν g ε y.1 y.2) x= -weight ν g ε x.1 x.2*x.2 b := by
  have d := momentumD_energy ν g ε b x
  unfold momentumD at *
  change fderiv ℝ (fun y => Real.exp (-energy ν g ε y)) x (momentumDirection b)=_
  have h : DifferentiableAt ℝ (fun y => -energy ν g ε y) x := ((smooth_energy (n:=n) (M:=M) ν g ε).differentiable (by simp) x).neg
  rw [fderiv_exp h,fderiv_fun_neg,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,d,smul_eq_mul,mul_neg,neg_mul]
  rfl

local notation "G" => gibbs n M ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem gibbs_weighted_integrable {f : Phase n M → ℝ} (a : Integrable f G) :
    Integrable (fun x : Phase n M => weight ν g ε x.1 x.2*f x) := by
  let Z := partition n M ν g ε
  have p : 0<Z := partition_pos hν hg he
  have m := ((weight_continuous (n:=n) (M:=M) ν g ε).div_const Z).measurable.ennreal_ofReal
  rw [gibbs,integrable_withDensity_iff_integrable_smul' m
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at a
  apply (a.const_mul Z).congr
  filter_upwards with x
  have q : 0≤weight ν g ε x.1 x.2/Z := div_nonneg (Real.exp_pos _).le p.le
  change Z*((ENNReal.ofReal (weight ν g ε x.1 x.2/Z)).toReal*f x)=_
  rw [ENNReal.toReal_ofReal q]
  field_simp [p.ne']

theorem gibbs_momentum_parts (b : I) {f : Phase n M → ℝ} (c : ContDiff ℝ ∞ f)
    (a : Integrable f G) (d : Integrable (momentumD b f) G)
    (p : Integrable (fun x => x.2 b*f x) G) :
    (∫ x, momentumD b f x ∂G)=∫ x, x.2 b*f x ∂G := by
  let w := fun x : Phase n M => weight ν g ε x.1 x.2
  have hw : ContDiff ℝ ∞ w := (smooth_energy ν g ε).neg.exp
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure (Phase n M)).IsAddHaarMeasure := by
    change ((volume : Measure (Field n M)).prod volume).IsAddHaarMeasure
    infer_instance
  have e : (∫ x, w x*momentumD b f x)= -∫ x, momentumD b w x*f x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · apply (gibbs_weighted_integrable hν hg he p).neg.congr
      filter_upwards with x
      change -(w x*(x.2 b*f x))=momentumD b w x*f x
      rw [show momentumD b w x= -w x*x.2 b from weight_momentum ν g ε b x]
      ring
    · exact gibbs_weighted_integrable hν hg he d
    · exact gibbs_weighted_integrable hν hg he a
    · exact fun x _ => hw.differentiable (by simp) x
    · exact fun x _ => c.differentiable (by simp) x
  rw [gibbs_integral_eq hν hg he,gibbs_integral_eq hν hg he]
  congr 1
  refine e.trans ?_
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [show momentumD b w x= -weight ν g ε x.1 x.2*x.2 b from weight_momentum ν g ε b x]
  ring

theorem gibbs_twice_integrable (b : I) {f : Phase n M → ℝ} (c : ContDiff ℝ ∞ f)
    (a : Integrable f G) (d : Integrable (momentumD b f) G)
    (dd : Integrable (momentumD b (momentumD b f)) G)
    (p : Integrable (fun x => x.2 b*f x) G)
    (pd : Integrable (fun x => x.2 b*momentumD b f x) G)
    (pp : Integrable (fun x => x.2 b*(x.2 b*f x)) G) :
    (∫ x, momentumD b (momentumD b f) x ∂G)=∫ x, (x.2 b^2-1)*f x ∂G := by
  have k : ContDiff ℝ ∞ (fun x => x.2 b*f x) :=
    (show ContDiff ℝ ∞ (fun x : Phase n M => x.2 b) by fun_prop).mul c
  have i : Integrable (momentumD b (fun x => x.2 b*f x)) G := by
    rw [funext (momentum_times b c)]
    exact pd.add a
  have e := gibbs_momentum_parts hν hg he b k p i pp
  simp_rw [momentum_times b c] at e
  rw [integral_add pd a] at e
  rw [gibbs_momentum_parts hν hg he b (momentum_smoothD c b) d dd pd,
    show (fun x => (x.2 b^2-1)*f x)=(fun x => x.2 b*(x.2 b*f x)-f x) from funext (fun _ => by ring),
    integral_sub pp a,←e,add_sub_cancel_right]


end
end SlabHeat3D
