import SlabHeat3D.PhaseFiltration
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

/-- Test functions orthogonal to f. Include integrability explicitly
so that an undefined integral cannot certify orthogonality. -/
def orthogonalTests (m : Measure Ph) (f : Ph → ℂ) : Submodule ℂ (Ph → ℂ) where
  carrier := {p | Integrable (fun x => conj (p x)*f x) m ∧ (∫ x,conj (p x)*f x ∂m)=0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,ep⟩ ⟨hq,eq⟩
    simp only [Set.mem_setOf_eq,Pi.add_apply,map_add,add_mul]
    exact ⟨hp.add hq,by rw [integral_add hp hq,ep,eq,add_zero]⟩
  smul_mem' := by
    rintro c p ⟨hp,ep⟩
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
    exact ⟨hp.const_mul _,by rw [integral_const_mul,ep,mul_zero]⟩

def energyTop (B : Matrix I I ℝ) (K : (Fin k → J) → ℂ) (x : Ph) :=
  ∑ a,(slotWeight (energyChart B x) a:ℂ)*K a

def energyAppellTensor (B : Matrix I I ℝ) (m : Measure Ph) (K : (Fin k → J) → ℂ) (x : Ph) :=
  ∑ a,(energyAppell B m a x:ℂ)*K a

/-- R20 (173), positive degree. The difference from the prescribed
homogeneous polynomial has strictly lower degree. -/
def IsGibbsGrade (B : Matrix I I ℝ) (m : Measure Ph) (K : (Fin (L+1) → J) → ℂ)
    (f : Ph → ℂ) : Prop :=
  f-energyTop B K ∈ phasePolys n M L ∧ phasePolys n M L ≤ orthogonalTests m f

omit [NeZero M] in
theorem complex_square_real {m : Measure Ph} {f : Ph → ℂ}
    (hi : Integrable (fun x => conj (f x)*f x) m) :
    Integrable (fun x => ‖f x‖^2) m ∧
    (∫ x,conj (f x)*f x ∂m)=((∫ x,‖f x‖^2 ∂m:ℝ):ℂ) := by
  have e (x : Ph) : conj (f x)*f x=((‖f x‖^2:ℝ):ℂ) := by
    rw [Complex.conj_mul',Complex.ofReal_pow]
  simp_rw [e] at hi ⊢
  have b : Integrable (fun x => Complex.re ((‖f x‖^2:ℝ):ℂ)) m := hi.re
  exact ⟨by simpa only [Complex.ofReal_re] using b,integral_complex_ofReal⟩

include hν hg he in
theorem gibbs_grade_unique {B : Matrix I I ℝ} {K : (Fin (L+1) → J) → ℂ} {f g' : Ph → ℂ}
    (hf : IsGibbsGrade B γ K f) (hg' : IsGibbsGrade B γ K g') : f=g' := by
  have hd : f-g' ∈ phasePolys n M L := by
    simpa only [sub_sub_sub_cancel_right] using (phasePolys n M L).sub_mem hf.1 hg'.1
  have a := hf.2 hd
  have b := hg'.2 hd
  have hi : Integrable (fun x => conj ((f-g') x)*((f-g') x)) γ := by
    simp only [Pi.sub_apply,mul_sub]
    exact a.1.sub b.1
  have hz : (∫ x,conj ((f-g') x)*((f-g') x) ∂γ)=0 := by
    simp only [Pi.sub_apply,mul_sub]
    exact (integral_sub a.1 b.1).trans (by rw [a.2,b.2,sub_self])
  obtain ⟨it,eq⟩ := complex_square_real hi
  rw [eq,Complex.ofReal_eq_zero] at hz
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) it).mp hz
  have cont := phase_polys_continuous hd
  have e := gibbs_continuous_faithful hν hg he (cont.norm.pow 2) continuous_zero ae
  funext x
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun e x)))

end
end SlabHeat3D
