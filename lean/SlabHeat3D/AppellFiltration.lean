import SlabHeat3D.AppellLeading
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

variable (B : Matrix (Site n M) (Site n M) ℝ) (m : Measure (Phase n M)) [IsProbabilityMeasure m]
local notation "Y" => fun (i : J) (x : Ph) => energyChart B x i

theorem appell_subset_in_span (a : Fin k → J) (s : Finset (Fin k)) (hs : s.card≤L) :
    (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ)) ∈
      Submodule.span ℂ (Set.range (fun d : T => fun x => (normalizedAppell B m d x:ℂ))) := by
  let p := (s.orderEmbOfFin rfl).toEmbedding
  let i : Fin (L+1) := ⟨s.card,Nat.lt_succ_of_le hs⟩
  let d : T := ⟨i,a ∘ p⟩
  have e (x : Ph) : appellCoefficient m (Y ∘ a) s x=energyAppell B m d.2 x := by
    have u := appell_map m (Y ∘ a) p univ x
    rw [show univ.map p=s from map_orderEmbOfFin_univ s rfl] at u
    exact u
  have pos : 0<Real.sqrt (d.1.val.factorial:ℝ) := by positivity
  have eq : (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ))=
      (Real.sqrt (d.1.val.factorial:ℝ):ℂ) • (fun x => (normalizedAppell B m d x:ℂ)) := by
    funext x
    rw [e,Pi.smul_apply,smul_eq_mul,←Complex.ofReal_mul,normalizedAppell,mul_div_cancel₀ _ pos.ne']
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))

/-- R20 (173) tests every lower polynomial, in the original phase
variables. This equality includes both parities at every finite cutoff. -/
theorem appell_span_phase_polys (A : Matrix I I ℝ) (inv : A*B=1) :
    Submodule.span ℂ (Set.range (fun a : T => fun x => (normalizedAppell B m a x:ℂ)))=
      phasePolys n M L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨a,rfl⟩
    exact normalized_appell_poly B m a
  · apply phase_polys_le_of_slots B A inv
    intro d hd a
    rw [energy_slot_from_appell B m a]
    apply Submodule.sum_mem
    intro s _
    exact Submodule.smul_mem _ _ (appell_subset_in_span B m a s
      ((card_le_univ s).trans (by simpa using hd)))

end
end SlabHeat3D
