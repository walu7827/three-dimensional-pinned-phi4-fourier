import SlabHeat3D.ShiftFrozenMode
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- R9 §3. The same finite list gives the frozen symbol and the
quantization approximating the entire free Hessian. Wrapped shifts
are exact on the torus, including sites crossing the normal seam. -/
theorem shift_freeze_blocks {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym} (h : HasBlocks A f) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → SlabMode),
      (∀ x i j,slabSymbol P x i j=f x i j) ∧
      (∀ a,∃ p : ℤ,∃ c : ℂ,∀ X,(P a).coeff X=c*fourier p (unitAngle X)) ∧
      Tendsto (fun n => hsDistance (A n) (slabQuantize P)) atTop (𝓝 0) := by
  unfold HasBlocks HasRows at h
  choose κ k T b c using h
  dsimp only at b c
  letI := k
  let ι := (i : Bool) × (j : Bool) × κ i j
  let t := fun a : ι => T a.1 a.2.1 a.2.2
  let P := fun a : ι => shiftMode a.1 a.2.1 (t a) (t a).limit
  let Q := fun n => fun a : ι => shiftMode a.1 a.2.1 (t a) ((t a).weight n)
  have eq (n) (i j : Bool) (x y : S n) :
      slabQuantize (Q n) (energyIndex i x) (energyIndex j y)=
        A n (energyIndex i x) (energyIndex j y) := by
    rw [b i j n x y]
    unfold slabQuantize
    simp only [ι,Q,t,Fintype.sum_sigma,shift_mode_entry]
    cases i <;> cases j <;> simp
  have e (n) : A n=slabQuantize (Q n) := by
    ext x y : 1
    cases x <;> cases y
    · exact (eq n false false _ _).symm
    · exact (eq n false true _ _).symm
    · exact (eq n true false _ _).symm
    · exact (eq n true true _ _).symm
  refine ⟨ι,inferInstance,P,?_,fun a => ⟨(t a).freq,(t a).limit,fun _ => rfl⟩,?_⟩
  · intro x i j
    rw [c i j x]
    unfold slabSymbol
    simp only [ι,P,t,Fintype.sum_sigma,shift_mode_symbol]
    cases i <;> cases j <;> simp
  · simp_rw [e]
    exact shift_modes_limit (m:=m) (fun a : ι => a.1) (fun a => a.2.1) t

end
end SlabHeat3D
