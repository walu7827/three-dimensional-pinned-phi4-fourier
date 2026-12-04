import SlabHeat3D.StripCoefficients
import Mathlib.Analysis.Fourier.AddCircle
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

theorem summable_abs_exponential {r : ℝ} (rp : 0<r) :
    Summable (fun n : ℤ => Real.exp (-r*|(n:ℝ)|)) := by
  have h := summable_geometric_of_norm_lt_one (x:=Real.exp (-r))
    (by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; exact neg_lt_zero.mpr rp)
  have e (n : ℕ) : Real.exp (-r*(n:ℝ))=Real.exp (-r)^n := by rw [mul_comm,Real.exp_nat_mul]
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,Nat.abs_cast,e] using And.intro h h

theorem StripData.real_continuous {r K : ℝ} {f : ℂ → ℂ} (hf : StripData r K f) (rp : 0<r) :
    Continuous (fun x : ℝ => f x) :=
  continuous_iff_continuousAt.mpr (fun x =>
    (hf.diff x (by simpa using rp.le)).continuousAt.comp Complex.continuous_ofReal.continuousAt)

private theorem trig_basis (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2*π))=Complex.exp ((n:ℂ)*x*I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem strip_fourier_series {r K : ℝ} (rp : 0<r) {f : ℂ → ℂ} (hf : StripData r K f) (x : ℝ) :
    HasSum (fun n : ℤ => modeCoeff f n*Complex.exp ((n:ℂ)*x*I)) (f x) := by
  letI : Fact (0<2*π) := ⟨by positivity⟩
  have per : Function.Periodic (fun t : ℝ => f t) (2*π) := by
    intro t; push_cast; exact hf.periodic _
  let g : C(AddCircle (2*π),ℂ) := ⟨per.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
      (hf.real_continuous rp)⟩
  have e (n : ℤ) : fourierCoeff g n=modeCoeff f n := by
    rw [fourierCoeff_eq_intervalIntegral g n 0]
    have ge (t : ℝ) : g t=f t := per.lift_coe _
    simp only [modeCoeff,zero_add,trig_basis,ge,smul_eq_mul,Int.cast_neg,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,one_div]
  have sum : Summable (fourierCoeff g) :=
    ((summable_abs_exponential rp).mul_left K).of_norm_bounded (fun n => by
      rw [e]; exact mode_coefficient_decay rp hf n)
  have h := has_pointwise_sum_fourier_series_of_summable sum (x : AddCircle (2*π))
  simp only [e,trig_basis,smul_eq_mul] at h
  exact h

end
end SlabHeat3D
