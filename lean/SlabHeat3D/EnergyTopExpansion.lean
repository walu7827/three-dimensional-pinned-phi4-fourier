import SlabHeat3D.EnergyDecoding
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

private def belowTop : ℕ → (Ph → ℝ) → Prop
  | 0, f => f=0
  | 1, f => f=0
  | k+2, f => Pol k f

private theorem belowZero (k : ℕ) : belowTop k (0 : Ph → ℝ) := by
  match k with
  | 0 | 1 => rfl
  | k+2 => exact ParityPolynomial.zero k

private theorem belowAdd {f g : Ph → ℝ} (hf : belowTop d f) (hg : belowTop d g) :
    belowTop d (fun x => f x+g x) := by
  match d with
  | 0 | 1 => simp_all [belowTop]; rfl
  | k+2 => exact ParityPolynomial.add hf hg

private theorem belowScale {f : Ph → ℝ} (c : ℝ) (hf : belowTop d f) :
    belowTop d (fun x => c*f x) := by
  match d with
  | 0 | 1 => simp_all [belowTop]; rfl
  | k+2 => exact ParityPolynomial.scale c hf

private theorem belowFactor {f : Ph → ℝ} (l : Ph →L[ℝ] ℝ) (hf : belowTop d f) :
    belowTop (d+1) (fun x => l x*f x) := by
  match d with
  | 0 => simp_all [belowTop]; rfl
  | 1 =>
    change f=0 at hf
    subst f
    simp only [Pi.zero_apply,mul_zero]
    exact ParityPolynomial.zero 0
  | k+2 => exact ParityPolynomial.factor l (show Pol k f from hf)

private theorem topExpansion (U A : Matrix I I ℝ) (h : A*U=1)
    {f : Ph → ℝ} (hf : Pol d f) :
    ∃ a : SlotArray J d, ∃ r, belowTop d r ∧ ∀ x,f x=energySlots U a x+r x := by
  induction hf with
  | const c =>
    refine ⟨fun _ => c,0,belowZero _,fun x => ?_⟩
    simp [energySlots,slotEval,slotPair,slotWeight]
  | zero k =>
    refine ⟨0,0,belowZero _,fun x => ?_⟩
    simp [energySlots,slotEval,slotPair]
  | pad hf _ =>
    refine ⟨0,_,hf,fun x => ?_⟩
    simp [energySlots,slotEval,slotPair]
  | add _ _ i j =>
    obtain ⟨a,r,u,e⟩ := i
    obtain ⟨b,s,w,t⟩ := j
    refine ⟨a+b,_,belowAdd u w,fun x => ?_⟩
    dsimp only
    rw [e,t]
    simp only [energySlots,slotEval,slotPair,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  | scale c _ i =>
    obtain ⟨a,r,u,e⟩ := i
    refine ⟨fun t => c*a t,_,belowScale c u,fun x => ?_⟩
    dsimp only
    rw [e]
    simp only [energySlots,slotEval,slotPair,mul_assoc,←Finset.mul_sum,mul_add]
  | factor l _ i =>
    obtain ⟨a,r,u,e⟩ := i
    let b := fun j => l (decodeEnergy A (Pi.single j 1))
    refine ⟨fun t => b (t 0)*a (slotTail t),_,belowFactor l u,fun x => ?_⟩
    dsimp only
    unfold energySlots at e ⊢
    rw [e,slot_eval_prepend b a]
    unfold b
    rw [energy_linear_expansion U A h,mul_add]

theorem energy_top_expansion (U A : Matrix I I ℝ) (h : A*U=1)
    {f : Ph → ℝ} (hf : Pol (d+2) f) :
    ∃ a : SlotArray J (d+2), ∃ r, Pol d r ∧ ∀ x,f x=energySlots U a x+r x :=
  topExpansion U A h hf


end
end SlabHeat3D
