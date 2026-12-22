import SlabHeat3D.M4Glue
import SlabHeat3D.SlotObservable
import SlabHeat3D.GibbsDegreeParity
import SlabHeat3D.RealGradeParity

/-!
# M4: the real slot grades are the complex Gibbs grades of le:graded

growing.tex writes `Π_jx=O_jx_j` with `O_j` the true orthogonal realization of
le:graded. On the real side `O_j` is `slotObservable`; the Gram and diagonal
estimates of le:graded (`DiagonalGradeEstimate`) are stated for the complex
realization `IsGibbsGrade`. For even degree they agree: the real grade of a real
slot array, read as a complex function, is the complex Gibbs grade of the same
array.
-/

namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "v" => realTrial hν hg he

/-- A real slot array as complex coefficients. -/
def cSlots {d : ℕ} (a : SlotArray J d) : (Fin d → J) → ℂ := fun t => (a t:ℂ)

theorem energyTop_cSlots (U : Matrix I I ℝ) {d : ℕ} (a : SlotArray J d) (x : Ph) :
    energyTop U (cSlots a) x=(energySlots U a x:ℂ) := by
  simp only [energyTop,cSlots,energySlots,slotEval,slotPair]
  push_cast
  exact sum_congr rfl fun _ _ => mul_comm _ _

include hν hg he in
/-- A real polynomial of even degree `2i+2`, orthogonal to the polynomials of
degree `≤2i`, is orthogonal to all complex polynomials of degree `≤2i+1`. -/
theorem even_grade_tests {i : ℕ} {f : Ph → ℝ} (hf : Pol (2*i+2) f) (o : v hf.temperate ∈
    (gibbsPolynomialSpace (n:=n) (M:=M) hν hg he (2*i))ᗮ) :
    phasePolys n M (2*i+1) ≤ orthogonalTests γ (fun x => (f x:ℂ)) := by
  apply Submodule.span_le.mpr
  rintro q ⟨d,hd,p,hp,rfl⟩
  have hint : Integrable (fun x => p x*f x) γ :=
    (physical_temperate_integrable hν hg he (hp.temperate.mul hf.temperate)).1
  have zero : (∫ x,p x*f x ∂γ)=0 := by
    rcases Nat.even_or_odd d with ⟨r,hr⟩|⟨r,hr⟩
    · have hp' : Pol (2*i) p := pad_same_parity hp (by omega) (by omega)
      exact (real_trial_orthogonal hν hg he hf.temperate).mp o p hp'
    · have := physical_gibbs_even_odd_orthogonal (j:=i+1) (k:=r) ν g ε
        (show Pol (2*(i+1)) f by simpa [mul_add] using hf) (show Pol (2*r+1) p by rw [← hr]; exact hp)
      simpa [mul_comm] using this
  have e : (fun x => conj ((p x:ℂ))*(f x:ℂ))=fun x => ((p x*f x : ℝ):ℂ) := by
    funext x; simp
  refine ⟨?_,?_⟩
  · change Integrable (fun x => conj ((p x:ℂ))*(f x:ℂ)) γ
    rw [e]; exact hint.ofReal
  · change (∫ x,conj ((p x:ℂ))*(f x:ℂ) ∂γ)=0
    rw [e,integral_complex_ofReal,zero]; simp

/-- **The real grade of `a` is the complex Gibbs grade of `a`.** -/
theorem slot_complex_grade (U : Matrix I I ℝ) {i : ℕ} (a : SlotArray J (2*i+2)) :
    ∃ f : Ph → ℝ,∃ hf : Pol (2*i+2) f,
      v hf.temperate=(slotObservable hν hg he (d:=2*i) U a).val ∧
      IsGibbsGrade (L:=2*i+1) U γ (cSlots a) (fun x => (f x:ℂ)) := by
  obtain ⟨b,hb,w⟩ := slot_lower_correction hν hg he (d:=2*i) U a
  have hf := (energy_slots_degree U a).sub hb.pad
  refine ⟨_,hf,w,?_,?_⟩
  · have e : (fun x => ((energySlots U a x-b x:ℝ):ℂ))-energyTop U (cSlots a)=
        fun x => (((-1:ℝ)*b x:ℝ):ℂ) := by
      funext x
      simp only [Pi.sub_apply,energyTop_cSlots]; push_cast; ring
    rw [e]
    exact Submodule.subset_span ⟨2*i,by omega,_,hb.scale (-1),rfl⟩
  · have o : v hf.temperate ∈ (gibbsPolynomialSpace (n:=n) (M:=M) hν hg he (2*i))ᗮ := by
      rw [w]; exact (slotObservable hν hg he U a).property.2
    exact even_grade_tests hν hg he hf o

end

end SlabHeat3D
