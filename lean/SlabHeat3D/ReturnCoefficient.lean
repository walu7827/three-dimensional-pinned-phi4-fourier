import SlabHeat3D.SlabAdjoint
import SlabHeat3D.GradeStarTransfer
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
private theorem self_energy {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (∑ i,conj (x i)*x i)=(cMass x:ℂ) := by
  simp only [cMass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

/-- The unknown complex scalar in (49) is tested against the input.
This bound never divides by either wall amplitude. -/
theorem return_coefficient_error (t : ℝ) (v : E → ℂ) (c : ℂ) :
    ‖(cMass (slabEvolution U t v):ℂ)-c*(cMass v:ℂ)‖≤
      cLength v*cLength (slabAdjoint U t (slabEvolution U t v)-c • v) := by
  have h := coeff_pair_le v (slabAdjoint U t (slabEvolution U t v)-c • v)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
    slab_adjoint_pair,self_energy] at h
  have e : (∑ i,conj (v i)*(c*v i))=c*(cMass v:ℂ) := by
    rw [←self_energy,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rwa [e] at h

theorem length_difference_limit {ι : ℕ → Type*} [∀ n,Fintype (ι n)]
    {x y : ∀ n,ι n → ℂ} {L : ℝ}
    (e : Tendsto (fun n => cLength (x n-y n)) atTop (𝓝 0))
    (h : Tendsto (fun n => cLength (y n)) atTop (𝓝 L)) :
    Tendsto (fun n => cLength (x n)) atTop (𝓝 L) := by
  have d : Tendsto (fun n => cLength (x n)-cLength (y n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) e
    simp only [coeff_length,WithLp.toLp_sub]
    exact abs_norm_sub_norm_le _ _
  simpa only [sub_add_cancel,zero_add] using d.add h

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {B : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ}
    {v : ∀ n,SlabCoord (Site n (m n)) → ℂ} {t : ℕ → ℝ} {c : ℕ → ℂ} {R : ℝ}
local notation "W" => (fun n => slabEvolution (B n) (t n) (v n))
local notation "H" => (fun n => slabAdjoint (B n) (t n) (W n))

/-- Replace the scalar from the two passages by the limiting output
energy. Only the initial mass, which tends to one, is divided out. -/
theorem identify_return_coefficient
    (hv : Tendsto (fun n => cLength (v n)) atTop (𝓝 1))
    (hw : Tendsto (fun n => cMass (W n)) atTop (𝓝 R))
    (he : Tendsto (fun n => cLength (H n-c n • v n)) atTop (𝓝 0)) :
    Tendsto (fun n => cLength (H n-(R:ℂ) • v n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n => (cMass (v n):ℂ)) atTop (𝓝 1) := by
    simpa only [c_length_sq,one_pow,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp (hv.pow 2)
  have b : Tendsto (fun n => (cMass (W n):ℂ)) atTop (𝓝 (R:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hw
  have d : Tendsto (fun n => (cMass (W n):ℂ)-c n*(cMass (v n):ℂ)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have z := hv.mul he
    rw [mul_zero] at z
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => return_coefficient_error (B n) (t n) (v n) (c n)) z
  have l : Tendsto c atTop (𝓝 (R:ℂ)) := by
    have q := (b.sub d).div a one_ne_zero
    rw [sub_zero,div_one] at q
    apply q.congr'
    filter_upwards [a.eventually_ne one_ne_zero] with n hn
    simp only [Pi.div_apply,sub_sub_cancel]
    exact mul_div_cancel_right₀ _ hn
  have z := he.add ((l.sub_const (R:ℂ)).norm.mul hv)
  simp only [sub_self,norm_zero,zero_mul,zero_add] at z
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) z
  have e := coeff_add (H n-c n • v n) ((c n-(R:ℂ)) • v n)
  rw [coeff_smul,sub_smul,sub_add_sub_cancel] at e
  exact e

end
end SlabHeat3D
