import SlabHeat3D.NewTripleRead
import SlabHeat3D.LengthIntegral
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

open Set

def freshCost (ν g C : ℝ) := readingScale ν ^ 3*newLegCost ν g C

include hg in
theorem fresh_cost_pos {C : ℝ} (hc : 0<C) : 0<freshCost ν g C :=
  mul_pos (pow_pos (reading_scale_pos _) _) (new_leg_cost_pos hg hc)

theorem new_triple_length {t h D C : ℝ} (ht : 0≤t) (hp : 0≤h) (win : t+h≤D) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (T : I → ComplexSlots J k) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cLength (timedRead U h e c (propagateSlots U t (newTriple U T)))≤
      markDecay t*(freshCost ν g C*Real.sqrt (∑ i,cMass (T i))) := by
  have a := new_triple_mass hν hg he hs ht hp
    (new_leg_entry_bound hν hg he hs (add_nonneg ht hp) hc.le
      (fun r hr => decay r ⟨hr.1,hr.2.trans win⟩)) T e hit c
  have p := new_leg_cost_pos (ν:=ν) hg hc
  have q := reading_scale_pos ν
  have m := mark_decay_pos (add_nonneg ht hp)
  have z := Real.sqrt_le_sqrt a
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at z
  apply z.trans
  unfold freshCost
  rw [show readingScale ν ^ 3*(newLegCost ν g C*markDecay (t+h))*
    Real.sqrt (∑ i,cMass (T i))=markDecay (t+h)*
    (readingScale ν ^ 3*newLegCost ν g C*Real.sqrt (∑ i,cMass (T i))) by ring]
  exact mul_le_mul_of_nonneg_right (mark_decay_anti ht (le_add_of_nonneg_right hp)) (by positivity)

theorem propagated_read_cont (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (z : (Fin d → J) × I) :
    Continuous (fun t => timedRead B h e c (propagateSlots B t K) z) := by
  have a := coefficient_cont B
  unfold timedRead propagateSlots tensorEntry
  fun_prop

end
end SlabHeat3D
