import SlabHeat3D.BothMarkedCases
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- The complex form of the paper's permutation average. -/
def symSlots {X : Type*} (K : ComplexSlots X k) : ComplexSlots X k :=
  (((k.factorial:ℝ)⁻¹:ℝ):ℂ) • ∑ p : Equiv.Perm (Fin k),K ∘ slotPerm p

theorem sym_slots_parts {X : Type*} (K : ComplexSlots X k) :
    Complex.re ∘ symSlots K=slotSym (Complex.re ∘ K) ∧
    Complex.im ∘ symSlots K=slotSym (Complex.im ∘ K) := by
  constructor <;> funext v <;>
    simp only [Function.comp_apply,symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.re_sum,Complex.im_sum,slotSym,div_eq_mul_inv,
      mul_comm (k.factorial:ℝ)⁻¹]

theorem raise_average (A : Mat) (K : ComplexSlots J (k+1)) :
    complexRaise A K=((-((k:ℝ)+1):ℝ):ℂ) • symSlots (rawRise A (symSlots K)) := by
  have r := sym_slots_parts (rawRise A (symSlots K))
  have t := raw_rise_parts A (symSlots K)
  have a := sym_slots_parts K
  rw [t.1,t.2,a.1,a.2] at r
  funext v
  apply Complex.ext
  · simpa only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,
      complexRaise,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,slotRaise] using
      congrArg (fun f => -((k:ℝ)+1)*f v) r.1.symm
  · simpa only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Complex.im_ofReal_mul,
      complexRaise,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
      zero_add,slotRaise] using
      congrArg (fun f => -((k:ℝ)+1)*f v) r.2.symm

theorem permutation_average_bound {X : Type*} [Fintype X]
    (f : Equiv.Perm (Fin k) → X → ℂ) {H : ℝ} (h : ∀ p,cLength (f p)≤H) :
    cLength ((((k.factorial:ℝ)⁻¹:ℝ):ℂ) • ∑ p,f p)≤H := by
  have hp : 0<(k.factorial:ℝ) := by positivity
  have g := coeff_sum univ f H (fun p _ => h p)
  rw [card_univ,permutation_count] at g
  rw [coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  apply le_trans (mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le))
  · exact (inv_mul_cancel_left₀ hp.ne' H).le
  · simpa only [←sum_apply] using g

theorem sym_slots_length {X : Type*} [Fintype X] (K : ComplexSlots X k) :
    cLength (symSlots K)≤cLength K := by
  apply permutation_average_bound; intro p
  exact le_of_eq (congrArg Real.sqrt ((slotPerm p).sum_comp (fun v => ‖K v‖^2)))

end
end SlabHeat3D
