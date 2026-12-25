import SlabHeat3D.M4TwoNewSlab
import SlabHeat3D.Read193Rows
import SlabHeat3D.M4GradeBridge

/-!
# M4: the R22 two-leg reading of an M4 tensor is the M4 two-leg reading

`diag_q` takes the physical two-leg readings `read193 σ U 0 e c` of the complexified tensor
`cSlots Z` (marked slots `e`, rows `readingRowAt U 0=siteReadingRow U⁻¹` at the sites `σ_r i`).
The M4 readings of growing.tex (`readML` with the columns `rdCol`, used for le:gr-weak and
le:gr-read) at zero time read the same rows at the same sites. `read193_eq_readML`: the two
lengths agree, the remaining legs of `putMarks e` being those of `splitM (e∘inl)`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

section layout
variable {X : Type*} {k d : ℕ} (e : MarkLayout k d)

/-- The marked slots of a layout. -/
def mSlots : Fin 2 → Fin k := fun r => e (Sum.inl r)

theorem mSlots_inj : Injective (mSlots e) := fun _ _ h => Sum.inl_injective (e.injective h)

/-- The free slots of a layout are the remaining legs. -/
noncomputable def freeEq : Fin d ≃ RestM (mSlots e) :=
  Equiv.ofBijective (fun q => ⟨e (Sum.inr q),fun ⟨r,hr⟩ => by simp [mSlots] at hr⟩)
    ⟨fun a b h => Sum.inr_injective (e.injective (congrArg Subtype.val h)),fun r => by
      rcases hq : e.symm r.1 with a | q
      · exact absurd ⟨a,by rw [mSlots,← hq,Equiv.apply_symm_apply]⟩ r.2
      · exact ⟨q,Subtype.ext (by simp only; rw [← hq,Equiv.apply_symm_apply])⟩⟩

theorem freeEq_val (q : Fin d) : ((freeEq e q : RestM (mSlots e)) : Fin k)=e (Sum.inr q) := rfl

variable [Fintype X] [DecidableEq X]

theorem putMarks_split (b : Fin 2 → X) (v : Fin d → X) :
    putMarks e b v=(splitM (mSlots e) (mSlots_inj e)).symm (b,v ∘ (freeEq e).symm) := by
  funext r
  obtain ⟨q,rfl⟩ := e.surjective r
  cases q with
  | inl a =>
    simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    exact (splitM_symm_slot _ _ b _ a).symm
  | inr q =>
    simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    have := splitM_symm_rest (mSlots e) (mSlots_inj e) b (v ∘ (freeEq e).symm) (freeEq e q)
    rw [freeEq_val] at this
    rw [this]; simp

end layout


/-- **The two readings agree at zero time.** -/
theorem read193_eq_readML {k d : ℕ} (e : MarkLayout k d) (σ : Fin 2 → Equiv.Perm I) (c : Fin 2 → Bool)
    (Z : Ten J k) :
    cLength (EulerSum.read193 σ U 0 e c (cSlots Z.ofLp))=
      ‖readML (mSlots e) (mSlots_inj e) (rdCol hν hε hs (fun _ => 0) c (fun r i => some (σ r i))) Z‖ := by
  have row : ∀ (r : Fin 2) (i : I) (x : J),
      rdCol hν hε hs (fun _ => 0) c (fun r i => some (σ r i)) r i x=readingRowAt U 0 (c r) (σ r i) x := by
    intro r i x
    simp only [rdCol,mflow_zero,offCol,reading_row_zero]
  have term : ∀ (v : Fin d → J) (i : I),
      EulerSum.read193 σ U 0 e c (cSlots Z.ofLp) (v,i)=
        ((readM (mSlots e) (mSlots_inj e) (rdCol hν hε hs (fun _ => 0) c (fun r i => some (σ r i))) Z
          (i,v ∘ (freeEq e).symm) : ℝ) : ℂ) := by
    intro v i
    simp only [EulerSum.read193,EulerSum.readWeight193,readM,cSlots,row,putMarks_split e]
    push_cast; rfl
  rw [cLength,← Real.sqrt_sq (norm_nonneg (readML _ _ _ Z)),norm_readML_sq]
  congr 1
  rw [cMass,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← (Equiv.arrowCongr (freeEq e) (Equiv.refl J)).sum_comp]
  refine sum_congr rfl fun v _ => ?_
  rw [term,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  congr 3

end SlabHeat3D
