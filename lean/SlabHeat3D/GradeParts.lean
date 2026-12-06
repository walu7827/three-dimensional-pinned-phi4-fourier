import SlabHeat3D.DiagonalStarComparison
import SlabHeat3D.SlotObservable
import SlabHeat3D.ComplexSlots
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


/-- Both components have degree at most d and the parity of d. -/
def GradeParts (d : ℕ) (f : Ph → ℂ) : Prop :=
  Pol d (Complex.re ∘ f) ∧ Pol d (Complex.im ∘ f)

theorem parts_sub {f a : Ph → ℂ} (hf : GradeParts k f) (ha : GradeParts k a) :
    GradeParts k (f-a) := by
  simpa only [GradeParts,Function.comp_def,Pi.sub_apply,Complex.sub_re,Complex.sub_im] using
    And.intro (hf.1.sub ha.1) (hf.2.sub ha.2)

theorem parts_add {f a : Ph → ℂ} (hf : GradeParts k f) (ha : GradeParts k a) :
    GradeParts k (f+a) := by
  simpa only [GradeParts,Function.comp_def,Pi.add_apply,Complex.add_re,Complex.add_im] using
    And.intro (hf.1.add ha.1) (hf.2.add ha.2)

theorem parts_real_scale {f : Ph → ℂ} (hf : GradeParts k f) (r : ℝ) :
    GradeParts k ((r:ℂ) • f) := by
  simpa only [GradeParts,Function.comp_def,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] using And.intro (hf.1.scale r) (hf.2.scale r)

theorem parts_pad {f : Ph → ℂ} (hf : GradeParts k f) : GradeParts (k+2) f :=
  ⟨hf.1.pad,hf.2.pad⟩

theorem parts_phase {f : Ph → ℂ} (hf : GradeParts k f) : f ∈ phasePolys n M k := by
  have r : (fun x => ((f x).re:ℂ)) ∈ phasePolys n M k :=
    Submodule.subset_span ⟨k,le_rfl,_,hf.1,rfl⟩
  have i : (fun x => ((f x).im:ℂ)) ∈ phasePolys n M k :=
    Submodule.subset_span ⟨k,le_rfl,_,hf.2,rfl⟩
  have e : f=(fun x => ((f x).re:ℂ))+Complex.I • (fun x => ((f x).im:ℂ)) := by
    funext x; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I,Complex.re_add_im]
  rw [e]
  exact Submodule.add_mem _ r (Submodule.smul_mem _ _ i)

theorem top_parts (B : Matrix I I ℝ) (K : ComplexSlots J k) :
    Complex.re ∘ energyTop B K=energySlots B (Complex.re ∘ K) ∧
    Complex.im ∘ energyTop B K=energySlots B (Complex.im ∘ K) := by
  constructor <;> funext x <;>
    simp [energyTop,energySlots,slotEval,slotPair,Complex.re_sum,Complex.im_sum,mul_comm]

theorem top_degree_parts (B : Matrix I I ℝ) (K : ComplexSlots J k) :
    GradeParts k (energyTop B K) := by
  rw [GradeParts,(top_parts B K).1,(top_parts B K).2]
  exact ⟨energy_slots_degree _ _,energy_slots_degree _ _⟩

def raisedTensor (A : Matrix I I ℝ) (K : symmetricTensors J (k+1)) :
    symmetricTensors J (k+3) :=
  ⟨complexRaise A K.val,by
    intro p t
    simp only [complexRaise,slot_raise_symmetric A _ p t]⟩

theorem parts_action {f : Ph → ℂ} (hf : GradeParts k f) (ν g ε : ℝ) :
    GradeParts (k+2) (equilibriumAction ν g ε f) := by
  simpa [GradeParts,Function.comp_def,equilibriumAction] using
    And.intro (physical_generator_degree ν g ε 0 hf.1) (physical_generator_degree ν g ε 0 hf.2)

end
end SlabHeat3D
