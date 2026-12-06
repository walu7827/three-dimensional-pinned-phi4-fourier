import SlabHeat3D.PhaseTopSplit
import SlabHeat3D.GibbsRise
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


omit [NeZero M] in
theorem grade_test_swap {m : Measure Ph} {f p : Ph → ℂ}
    (h : p ∈ orthogonalTests m f) : (∫ x,conj (f x)*p x ∂m)=0 := by
  have e := congrArg (starRingEnd ℂ) h.2
  simpa only [←integral_conj,map_mul,starRingEnd_self_apply,mul_comm,map_zero] using e

include hν hg he

theorem zero_of_self_test {f : Ph → ℂ} (hf : TG f) (z : (∫ x,conj (f x)*f x ∂γ)=0) :
    f=0 := by
  obtain ⟨hi,e⟩ := complex_square_real (tempered_pair_integrable hν hg he hf hf)
  rw [e,Complex.ofReal_eq_zero] at z
  have a := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp z
  have eq := gibbs_continuous_faithful hν hg he (hf.1.continuous.norm.pow 2) continuous_zero a
  funext x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun eq x))

/-- Finite polynomial elimination. Orthogonality to every top test
removes the entire top degree, pointwise, by positivity of Gibbs. -/
theorem strip_orthogonal_grade (A : Matrix I I ℝ) (inv : A*B=1) {f : Ph → ℂ}
    (hf : f ∈ phasePolys n M (k+1))
    (zero : ∀ K : symmetricTensors J (k+1),∀ a,IsGibbsGrade B γ K.val a →
      (∫ x,conj (a x)*f x ∂γ)=0) : f ∈ phasePolys n M k := by
  obtain ⟨K,hk⟩ := phase_top_split A inv hf
  obtain ⟨a,ha⟩ := any_grade_exists hν hg he B K.val
  have low : f-a ∈ phasePolys n M k := by
    simpa only [sub_sub_sub_cancel_right] using (phasePolys n M k).sub_mem hk ha.1
  have z := grade_test_swap (ha.2 low)
  simp only [Pi.sub_apply,mul_sub] at z
  rw [integral_sub (tempered_pair_integrable hν hg he (grade_growth ha) (phase_polys_growth hf))
    (tempered_pair_integrable hν hg he (grade_growth ha) (grade_growth ha)),zero K a ha,
    zero_sub,neg_eq_zero] at z
  rwa [zero_of_self_test hν hg he (grade_growth ha) z,sub_zero] at low

theorem opposite_parts_pair {f a : Ph → ℂ} (hf : GradeParts (k+1) f) (ha : GradeParts k a) :
    (∫ x,conj (a x)*f x ∂γ)=0 := by
  have i := tempered_pair_integrable hν hg he (phase_polys_growth (parts_phase ha))
    (phase_polys_growth (parts_phase hf))
  have mp := physical_gibbs_global_sign (n:=n) (M:=M) ν g ε
  have sign {d : ℕ} {p : Ph → ℂ} (h : GradeParts d p) (x : Ph) :
      p (-x)=((-1:ℝ)^d:ℝ) * p x := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]; exact h.1.parity x
    · rw [Complex.im_ofReal_mul]; exact h.2.parity x
  have e (x : Ph) : conj (a (-x))*f (-x)= -(conj (a x)*f x) := by
    rw [sign ha,sign hf,map_mul,Complex.conj_ofReal,pow_succ,Complex.ofReal_mul]
    have sq : ((-1:ℝ)^k)*((-1:ℝ)^k)=1 := by rw [←mul_pow]; simp
    rw [Complex.ofReal_neg,Complex.ofReal_one,show ∀ u v w : ℂ,u*v*(u*(-1)*w)= -(u*u*(v*w)) by intros; ring,←Complex.ofReal_mul,sq,Complex.ofReal_one,one_mul]
  rw [←mp.map_eq] at i
  have t := integral_map mp.aemeasurable i.aestronglyMeasurable
  rw [mp.map_eq] at t
  simp_rw [e,integral_neg] at t
  exact neg_eq_self.mp t.symm

end
end SlabHeat3D
