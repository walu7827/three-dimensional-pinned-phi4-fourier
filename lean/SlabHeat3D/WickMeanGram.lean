import SlabHeat3D.SlabMeanPair
import SlabHeat3D.SymmetricDegreeGram
import SlabHeat3D.RaiseAverage
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U


local notation "W" => energyAppell U H
local notation "Z" => energyAppellTensor U H

theorem wick_sym_value (K : ComplexSlots J k) :
    Z (symSlots K)=Z K := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  funext x
  have e (p : Equiv.Perm (Fin k)) :
      (∑ a,(W a x:ℂ)*K (slotPerm p a))=Z K x := by
    unfold energyAppellTensor
    conv_rhs => rw [←Equiv.sum_comp (slotPerm p)]
    simp_rw [energy_appell_perm U H p]
  change (∑ a,(W a x:ℂ)*symSlots K a)=_
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,
    mul_left_comm (W _ x:ℂ) (((k.factorial:ℝ)⁻¹:ℝ):ℂ),←mul_sum]
  simp_rw [mul_sum _ _ (W _ x:ℂ)]
  rw [sum_comm]
  simp only [e,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel_left₀ (show (k.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero k) _

theorem wick_sym_row (K : ComplexSlots J k) (a : Fin k → J) :
    (∑ b,(energyAppellGram U H a b:ℂ)*symSlots K b)=(k.factorial:ℂ)*symSlots K a := by
  have t := sym_slots_parts K
  have r : SlotSymmetric (Complex.re ∘ symSlots K) := t.1.symm ▸ slot_sym_symmetric _
  have i : SlotSymmetric (Complex.im ∘ symSlots K) := t.2.symm ▸ slot_sym_symmetric _
  apply Complex.ext
  · simpa only [Function.comp_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using
      harmonic_factorial_row hν zero_le_one he hs a _ r
  · simpa only [Function.comp_apply,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero] using
      harmonic_factorial_row hν zero_le_one he hs a _ i

theorem wick_complex_gram (K : ComplexSlots J k) :
    (∫ x,conj (Z K x)*Z K x ∂H)=
      ∑ a,conj (K a)*∑ b,(energyAppellGram U H a b:ℂ)*K b := by
  let p := fun a b x => conj (K a)*((W a x*W b x:ℝ):ℂ)*K b
  have m (a b) : Integrable (p a b) H :=
    ((harmonic_integrable hν zero_le_one he hs
      ((energy_appell_growth U H a).mul (energy_appell_growth U H b))).ofReal.const_mul _).mul_const _
  have e (x) : conj (Z K x)*Z K x=∑ a,∑ b,p a b x := by
    simp only [energyAppellTensor,map_sum,map_mul,Complex.conj_ofReal,sum_mul]
    simp only [mul_sum,p,Complex.ofReal_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => m a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => m a b),mul_sum]
  simp only [p,integral_mul_const,integral_const_mul,integral_complex_ofReal,energyAppellGram,mul_assoc]

/-- Symmetrization is applied only after averaging the ordered tensor.
This keeps the three designated labels fixed in the path estimate. -/
theorem ordered_wick_power (K : ComplexSlots J k) :
    slabPower H (Z K)≤(k.factorial:ℝ)*cMass K/slabVolume n M := by
  have e := wick_complex_gram hν he hs (symSlots K)
  have p : (∑ a,conj (symSlots K a)*∑ b,(energyAppellGram U H a b:ℂ)*symSlots K b)=
      (k.factorial:ℂ)*(cMass (symSlots K):ℂ) := by
    simp_rw [wick_sym_row hν he hs,mul_left_comm (conj _) (k.factorial:ℂ),
      Complex.conj_mul',←mul_sum,←Complex.ofReal_pow,←Complex.ofReal_sum]
    rfl
  rw [←slabPair_self,←wick_sym_value hν he hs K,slabPair,e,p,norm_div,norm_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg (symSlots K)),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos slab_volume_pos]
  have q := pow_le_pow_left₀ (show 0≤cLength (symSlots K) from Real.sqrt_nonneg _)
    (sym_slots_length K) 2
  rw [c_length_sq,c_length_sq] at q
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity)) slab_volume_pos.le

end
end SlabHeat3D.EulerSum
