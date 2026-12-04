import SlabHeat3D.EnergyTopExpansion
import SlabHeat3D.LowDegreeOrthogonality
import SlabHeat3D.GibbsFaithful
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

/-- All ordinary complex polynomials of degree at most L on the original
phase space. Both parities and constants are included. -/
def phasePolys (n M L : ℕ) [NeZero M] : Submodule ℂ (Phase n M → ℂ) :=
  Submodule.span ℂ {f | ∃ d≤L,∃ p,ParityPolynomial (Phase n M) d p ∧ f=fun x => (p x:ℂ)}

theorem phase_polys_mono (h : k≤L) : phasePolys n M k ≤ phasePolys n M L := by
  apply Submodule.span_mono
  rintro f ⟨d,hd,p,hp,rfl⟩
  exact ⟨d,hd.trans h,p,hp,rfl⟩

theorem phase_polys_continuous {f : Ph → ℂ} (hf : f ∈ phasePolys n M L) :
    Continuous f := by
  unfold phasePolys at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨_,_,p,hp,rfl⟩ := h
    exact Complex.continuous_ofReal.comp hp.temperate.1.continuous
  | zero => exact continuous_const
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (continuous_const (y:=c)).smul a

theorem energy_subset_poly (B : Matrix I I ℝ) (a : Fin k → J) (s : Finset (Fin k)) :
    ParityPolynomial Ph s.card (fun x => ∏ i ∈ s,energyChart B x (a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using ParityPolynomial.const (E:=Ph) 1
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_comm s.card 1]
    simp only [prod_insert hi]
    exact (energy_chart_linear_poly B (a i)).mul ih

/-- Invertibility of the actual energy chart lets the labelled monomials
test the entire phase polynomial space. Carry the already expanded
factors through the induction, without any parity restriction on L. -/
theorem phase_polys_le_of_slots (B A : Matrix I I ℝ) (inv : A*B=1)
    (W : Submodule ℂ (Ph → ℂ))
    (hw : ∀ d≤L,∀ a : Fin d → J,(fun x => (slotWeight (energyChart B x) a:ℂ)) ∈ W) :
    phasePolys n M L ≤ W := by
  apply Submodule.span_le.mpr
  rintro f ⟨d,hd,p,hp,rfl⟩
  suffices h : ∀ l,∀ a : Fin l → J,d+l≤L →
      (fun x => ((p x*slotWeight (energyChart B x) a:ℝ):ℂ)) ∈ W by
    simpa [slotWeight] using h 0 Fin.elim0 (by omega)
  clear hd
  induction hp with
  | const c =>
    intro l a hl
    simpa [Pi.smul_def] using W.smul_mem (c:ℂ) (hw l (by omega) a)
  | zero =>
    intro l a _
    simp only [zero_mul,Complex.ofReal_zero]
    exact W.zero_mem
  | pad _ ih => exact fun l a h => ih l a (by omega)
  | add _ _ i j =>
    intro l a h
    simpa only [add_mul,Complex.ofReal_add,Pi.add_def] using W.add_mem (i l a h) (j l a h)
  | scale c _ ih =>
    intro l a h
    simpa only [mul_assoc,Complex.ofReal_mul,Pi.smul_def,smul_eq_mul] using
      W.smul_mem (c:ℂ) (ih l a h)
  | @factor d p u _ ih =>
    intro l a h
    let c := fun j => u (decodeEnergy A (Pi.single j 1))
    have e : (fun x => ((u x*p x*slotWeight (energyChart B x) a:ℝ):ℂ))=
        ∑ j : J,(c j:ℂ) • (fun x => ((p x*slotWeight (energyChart B x) (slotCons j a):ℝ):ℂ)) := by
      funext x
      rw [←energy_linear_expansion B A inv u x]
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,Complex.ofReal_sum]
      apply sum_congr rfl
      intro j _
      have w : slotWeight (energyChart B x) (slotCons j a)=
          energyChart B x j*slotWeight (energyChart B x) a := by
        simp [slotWeight,Fin.prod_univ_succ,slotCons]
      rw [w,←Complex.ofReal_mul]
      unfold c
      exact congrArg Complex.ofReal (by ac_rfl)
    rw [e]
    exact W.sum_mem fun j _ => W.smul_mem _ (ih (l+1) (slotCons j a) (by omega))

end
end SlabHeat3D
