import SlabHeat3D.FreshRemainder
import SlabHeat3D.ReadingFrame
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


theorem attached_mass (b : J → ℝ) (T : ComplexSlots J k) :
    cMass (attachLeg b T)=legMass b*cMass T := by
  unfold cMass legMass
  rw [sum_slot_head,sum_mul]
  simp only [attachLeg,slot_head_cons,slot_tail_cons,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_sum]

theorem other_labels_mass {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {s : Fin (k+1)}
    {a : Fin (k+3)} (hm : (e (.inl r)).val<3) (hf : (e (.inr s)).val<3)
    (ha : a.val<3) (am : a≠e (.inl r)) (af : a≠e (.inr s))
    {t : ℝ} (ht : 0≤t) (i : I) (T : ComplexSlots J k) :
    (∑ y,∑ w,‖attachLeg (initialReading U t i) (propagateSlots U t T)
      (otherLabels e r s a (y,w))‖^2)≤readingScale ν ^ 2*cMass T := by
  let f := otherLabels (n:=n) (M:=M) e r s a
  let K := attachLeg (initialReading U t i) (propagateSlots U t T)
  have inj : Function.Injective f := other_labels_injective hm hf ha am af
  have h : (∑ p,‖K (f p)‖^2)≤cMass K := by
    rw [←sum_image (f:=fun v => ‖K v‖^2) inj.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [Fintype.sum_prod_type] at h
  apply h.trans
  unfold K
  rw [attached_mass]
  exact mul_le_mul (initial_reading_mass hν hg he hs ht i) (propagate_contract hν hg he hs ht T)
    (c_mass_nonneg _) (sq_nonneg _)

end
end SlabHeat3D
